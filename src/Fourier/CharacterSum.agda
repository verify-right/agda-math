{-# OPTIONS --safe --without-K #-}
-- Cancellation of character sums, and sums of products over vectors.
--
-- A finite abelian group is listed as Fin n; translation by an element h
-- is a permutation π. If χ(π x) ≈ c·χ(x) for all x (a character, with
-- c = χ(h)), then Σχ ≈ c·Σχ (`invariant`); if c − 1 has an inverse,
-- Σχ ≈ 0 (`vanish`). The inverse is an explicit witness: in a ring with
-- zero divisors c ≠ 1 alone does not suffice.
--
-- Sums over vectors x : Fin m → Fin n of a product ∏ᵢ fᵢ(xᵢ) factor as
-- ∏ᵢ Σᵣ fᵢ(r) (`sum-product`), so the sum vanishes when one factor sum
-- does (`sum-product-vanish`). With fᵢ(r) = ψ(zᵢr) for an additive
-- character ψ, this is orthogonality along a nonzero linear form x ↦ z·x.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Analysis/FiniteFourier.lean,
--   `New.sum_addChar_dotProduct`, `AddChar.map_sum_eq_prod`
--   (constructive counterpart: abstract finite group given by translation
--   permutations, explicit inverse of χ(h) − 1 in place of primitivity
--   over ℂ). The cancellation step is Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean,
--   `AddChar.sum_eq_zero_of_ne_one` (over a domain).
open import Algebra.Bundles using (CommutativeRing)
module Fourier.CharacterSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Vec.Functional using (_∷_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-permute)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_; _:-_; con)
open import Data.Integer.Base using (+_)

module _ {n} (χ : Fin n → Carrier) (π : Permutation n n) (c : Carrier) (shift : ∀ x → χ (π ⟨$⟩ʳ x) ≈ c * χ x) where

  invariant : sum χ ≈ c * sum χ
  invariant = begin
    sum χ                         ≈⟨ sum-permute χ π ⟩
    sum (λ x → χ (π ⟨$⟩ʳ x))       ≈⟨ sum-cong-≋ {n} shift ⟩
    sum (λ x → c * χ x)           ≈⟨ *-distribˡ-sum {n} c χ ⟨
    c * sum χ                     ∎

  vanish : ∀ u → u * (c - 1#) ≈ 1# → sum χ ≈ 0#
  vanish u inv = begin
    sum χ                         ≈⟨ trans (*-congʳ inv) (*-identityˡ _) ⟨
    u * (c - 1#) * sum χ          ≈⟨ solve 3 (λ u c s → u :* (c :- con (+ 1)) :* s := u :* (c :* s :- s)) refl u c (sum χ) ⟩
    u * (c * sum χ - sum χ)       ≈⟨ *-congˡ (+-congʳ (sym invariant)) ⟩
    u * (sum χ - sum χ)           ≈⟨ *-congˡ (-‿inverseʳ (sum χ)) ⟩
    u * 0#                        ≈⟨ zeroʳ u ⟩
    0#                            ∎

------------------------------------------------------------------------
-- Sums over vectors

-- Σ over all x : Fin m → Fin n.
sumVec : ∀ {n} m → ((Fin m → Fin n) → Carrier) → Carrier
sumVec ℕ.zero g = g (λ ())
sumVec {n} (ℕ.suc m) g = sum {n} (λ r → sumVec m (λ x → g (r ∷ x)))

-- ∏ over Fin m.
prod : ∀ {m} → (Fin m → Carrier) → Carrier
prod {ℕ.zero} f = 1#
prod {ℕ.suc m} f = f zero * prod (λ i → f (suc i))

sumVec-cong : ∀ {n} m {g h : (Fin m → Fin n) → Carrier} → (∀ x → g x ≈ h x) → sumVec m g ≈ sumVec m h
sumVec-cong ℕ.zero e = e _
sumVec-cong {n} (ℕ.suc m) e = sum-cong-≋ {n} (λ r → sumVec-cong m (λ x → e (r ∷ x)))

sumVec-scale : ∀ {n} m a (g : (Fin m → Fin n) → Carrier) → sumVec m (λ x → a * g x) ≈ a * sumVec m g
sumVec-scale ℕ.zero a g = refl
sumVec-scale {n} (ℕ.suc m) a g = trans (sum-cong-≋ {n} (λ r → sumVec-scale m a (λ x → g (r ∷ x)))) (sym (*-distribˡ-sum {n} a (λ r → sumVec m (λ x → g (r ∷ x)))))

sum-product : ∀ {n} m (f : Fin m → Fin n → Carrier) →
  sumVec m (λ x → prod (λ i → f i (x i))) ≈ prod (λ i → sum (f i))
sum-product ℕ.zero f = refl
sum-product {n} (ℕ.suc m) f = begin
  sum (λ r → sumVec m (λ x → f zero r * prod (λ i → f (suc i) (x i))))
    ≈⟨ sum-cong-≋ {n} (λ r → trans (sumVec-scale m (f zero r) _) (*-congˡ (sum-product m (λ i → f (suc i))))) ⟩
  sum (λ r → f zero r * prod (λ i → sum (f (suc i))))
    ≈⟨ *-distribʳ-sum {n} (prod (λ i → sum (f (suc i)))) (f zero) ⟨
  sum (f zero) * prod (λ i → sum (f (suc i))) ∎

private
  prod-zero : ∀ {m} (f : Fin m → Carrier) j → f j ≈ 0# → prod f ≈ 0#
  prod-zero f zero e = trans (*-congʳ e) (zeroˡ _)
  prod-zero f (suc j) e = trans (*-congˡ (prod-zero (λ i → f (suc i)) j e)) (zeroʳ _)

sum-product-vanish : ∀ {n} m (f : Fin m → Fin n → Carrier) j → sum (f j) ≈ 0# →
  sumVec m (λ x → prod (λ i → f i (x i))) ≈ 0#
sum-product-vanish m f j e = trans (sum-product m f) (prod-zero (λ i → sum (f i)) j e)
