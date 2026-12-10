{-# OPTIONS --safe --without-K #-}
-- Orthogonality of characters along a linear form.
--
-- K = Fin q is a finite ring (+, ·, 0 given as functions), ψ : K → R an
-- additive character into a commutative ring (ψ(a + b) = ψ(a)ψ(b),
-- ψ(0) = 1), orthogonal in one variable:
--   Σ_t ψ(z·t) = [z = 0]·q.
-- Then for z ∈ K^m, with z·x = Σ zᵢxᵢ,
--   Σ_{x ∈ K^m} ψ(z·x) = [z = 0]·q^m                         (`dot-orthogonal`):
-- ψ turns the dot product into a product (`ψ-dot`), and the sum of a
-- product over K^m is the product of the sums (`Fourier.CharacterSum.
-- sum-product`). One-variable orthogonality is where primitivity of ψ is
-- used (`Fourier.CharacterSum.vanish` gives the z ≠ 0 case).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Analysis/FiniteFourier.lean,
--   `New.sum_addChar_dotProduct`, `AddChar.map_sum_eq_prod` (constructive
--   counterpart: the one-variable orthogonality is a hypothesis).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Fourier.DotProduct {c ℓ} (R : CommutativeRing c ℓ) {q : ℕ}
  (_+ₖ_ _*ₖ_ : Fin q → Fin q → Fin q) (0ₖ : Fin q)
  (ψ : Fin q → CommutativeRing.Carrier R)
  (additive : ∀ a b → CommutativeRing._≈_ R (ψ (a +ₖ b)) (CommutativeRing._*_ R (ψ a) (ψ b)))
  (ψ-zero : CommutativeRing._≈_ R (ψ 0ₖ) (CommutativeRing.1# R))
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Nullary using (does)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Fourier.CharacterSum R using (sumVec; prod; sumVec-cong; sum-product)

ind : Bool → Carrier
ind true = 1#
ind false = 0#

dot : ∀ {m} → (Fin m → Fin q) → (Fin m → Fin q) → Fin q
dot {zero} z x = 0ₖ
dot {suc m} z x = (z fzero *ₖ x fzero) +ₖ dot (λ i → z (fsuc i)) (λ i → x (fsuc i))

-- [z = 0] coordinatewise.
all-zero : ∀ {m} → (Fin m → Fin q) → Bool
all-zero {zero} z = true
all-zero {suc m} z = does (z fzero ≟ 0ₖ) ∧ all-zero (λ i → z (fsuc i))

ψ-dot : ∀ {m} (z x : Fin m → Fin q) → ψ (dot z x) ≈ prod (λ i → ψ (z i *ₖ x i))
ψ-dot {zero} z x = ψ-zero
ψ-dot {suc m} z x = trans (additive _ _) (*-congˡ (ψ-dot (λ i → z (fsuc i)) (λ i → x (fsuc i))))

module _ (orthogonal : ∀ z → sum {q} (λ t → ψ (z *ₖ t)) ≈ ind (does (z ≟ 0ₖ)) * (q × 1#)) where

  private
    ind-∧ : ∀ a b → ind (a ∧ b) ≈ ind a * ind b
    ind-∧ true b = sym (*-identityˡ _)
    ind-∧ false b = sym (zeroˡ _)

    collect : ∀ {m} (z : Fin m → Fin q) → prod (λ i → ind (does (z i ≟ 0ₖ)) * (q × 1#)) ≈ ind (all-zero z) * (q × 1#) ^ m
    collect {zero} z = sym (*-identityʳ _)
    collect {suc m} z = begin
      (a * Q) * prod (λ i → ind (does (z (fsuc i) ≟ 0ₖ)) * Q)  ≈⟨ *-congˡ (collect (λ i → z (fsuc i))) ⟩
      (a * Q) * (b * Q ^ m)                                     ≈⟨ swap a Q b (Q ^ m) ⟩
      (a * b) * (Q * Q ^ m)                                     ≈⟨ *-congʳ (sym (ind-∧ (does (z fzero ≟ 0ₖ)) (all-zero (λ i → z (fsuc i))))) ⟩
      ind (all-zero z) * Q ^ suc m                              ∎
      where
      Q = q × 1#
      a = ind (does (z fzero ≟ 0ₖ))
      b = ind (all-zero (λ i → z (fsuc i)))
      swap : ∀ a Q b P → (a * Q) * (b * P) ≈ (a * b) * (Q * P)
      swap a Q b P = trans (*-assoc a Q (b * P)) (trans (*-congˡ (trans (sym (*-assoc Q b P)) (trans (*-congʳ (*-comm Q b)) (*-assoc b Q P))))
        (sym (*-assoc a b (Q * P))))

  dot-orthogonal : ∀ {m} (z : Fin m → Fin q) → sumVec m (λ x → ψ (dot z x)) ≈ ind (all-zero z) * (q × 1#) ^ m
  dot-orthogonal {m} z = begin
    sumVec m (λ x → ψ (dot z x))                      ≈⟨ sumVec-cong m (ψ-dot z) ⟩
    sumVec m (λ x → prod (λ i → ψ (z i *ₖ x i)))      ≈⟨ sum-product m (λ i t → ψ (z i *ₖ t)) ⟩
    prod (λ i → sum {q} (λ t → ψ (z i *ₖ t)))         ≈⟨ prod-cong (λ i → orthogonal (z i)) ⟩
    prod (λ i → ind (does (z i ≟ 0ₖ)) * (q × 1#))     ≈⟨ collect z ⟩
    ind (all-zero z) * (q × 1#) ^ m                   ∎
    where
    prod-cong : ∀ {k} {f g : Fin k → Carrier} → (∀ i → f i ≈ g i) → prod f ≈ prod g
    prod-cong {zero} e = refl
    prod-cong {suc k} e = *-cong (e fzero) (prod-cong (λ i → e (fsuc i)))
