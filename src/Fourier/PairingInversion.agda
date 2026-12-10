{-# OPTIONS --safe --without-K #-}
-- Fourier inversion for an orthogonal pairing of finite groups.
--
-- V = Fin n is an abelian group (+, −, 0 given as functions with the
-- laws used below), U = Fin m any finite set, and e : V → U → R a pairing
-- into a commutative ring that is a character in its first argument,
--   e(v + y, u) = e(v, u)·e(y, u),
-- and orthogonal,
--   Σ_u e(w, u) = m·[w = 0].
-- The transforms F f (u) = Σ_v f(v)·e(v, u) and G g (y) = Σ_u g(u)·e(y, u)
-- satisfy
--   G (F f) (y) = m · f(−y)                                  (`inversion`).
-- Proof: exchange the sums; the inner sum Σ_u e(v + y, u) vanishes unless
-- v = −y. With e(v, u) = ψ(tr(u v)) on matrices this is grh-lean
-- `Exchange.matrixFourier_matrixFourier`; with e(v, u) = ω^(vu) on ℤ/n it
-- is the inverse number-theoretic transform; the orthogonality hypothesis
-- is where primitivity of ψ is used (`Fourier.CharacterSum.vanish`).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Analysis/FiniteFourier.lean,
--   `New.Exchange.matrixFourier_matrixFourier` (generalization: any
--   orthogonal pairing, values in any commutative ring, orthogonality as a
--   hypothesis instead of primitivity of ψ over ℂ).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Fourier.PairingInversion {c ℓ} (R : CommutativeRing c ℓ) {n m : ℕ}
  (_⊕_ : Fin n → Fin n → Fin n) (⊖_ : Fin n → Fin n) (𝟎 : Fin n)
  (cancel : ∀ v y → (v ⊕ y) ≡ 𝟎 →
                    v ≡ ⊖ y)
  (inverse : ∀ y → ((⊖ y) ⊕ y) ≡ 𝟎)
  (e : Fin n → Fin m → CommutativeRing.Carrier R)
  (character : ∀ v y u → CommutativeRing._≈_ R (e (v ⊕ y) u) (CommutativeRing._*_ R (e v u) (e y u)))
  where

open CommutativeRing R
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary using (does; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)

-- [b] in R.
ind : Bool → Carrier
ind true = 1#
ind false = 0#

module _ (orthogonal : ∀ w → sum {m} (e w) ≈ ind (does (w ≟ 𝟎)) * (m × 1#)) where

  F : (Fin n → Carrier) → Fin m → Carrier
  F f u = sum {n} (λ v → f v * e v u)

  G : (Fin m → Carrier) → Fin n → Carrier
  G g y = sum {m} (λ u → g u * e y u)

  private
    -- Σ_v f(v)·[v + y = 0] = f(−y).
    pick : ∀ (f : Fin n → Carrier) y → sum {n} (λ v → f v * ind (does ((v ⊕ y) ≟ 𝟎))) ≈ f (⊖ y)
    pick f y = trans (sum-cong-≋ {n} (λ v → step v ((v ⊕ y) ≟ 𝟎) (v ≟ ⊖ y))) (delta (⊖ y))
      where
      step : ∀ v d d′ → f v * ind (does d) ≈ f v * ind (does {A = v ≡ ⊖ y} d′)
      step v (yes eq) (yes _) = refl
      step v (yes eq) (no ne) = Data.Empty.⊥-elim (ne (cancel v y eq))
        where import Data.Empty
      step v (no ne) (yes P.refl) = Data.Empty.⊥-elim (ne (inverse y))
        where import Data.Empty
      step v (no _) (no _) = refl
      delta : ∀ {k} (w : Fin k) {g : Fin k → Carrier} → sum {k} (λ v → g v * ind (does (v ≟ w))) ≈ g w
      delta {Data.Nat.Base.suc k} Data.Fin.Base.zero {g} = trans (+-cong (*-identityʳ _) (trans (sum-cong-≋ {k} (λ v → zeroʳ _)) (zero-sum k))) (+-identityʳ _)
        where import Data.Nat.Base; import Data.Fin.Base
              zero-sum : ∀ k → sum {k} (λ _ → 0#) ≈ 0#
              zero-sum Data.Nat.Base.zero = refl
              zero-sum (Data.Nat.Base.suc k) = trans (+-identityˡ _) (zero-sum k)
      delta {Data.Nat.Base.suc k} (Data.Fin.Base.suc w) {g} = trans (+-cong (zeroʳ _) (delta w {λ v → g (Data.Fin.Base.suc v)})) (+-identityˡ _)
        where import Data.Nat.Base; import Data.Fin.Base

  inversion : ∀ f y → G (F f) y ≈ f (⊖ y) * (m × 1#)
  inversion f y = begin
    sum {m} (λ u → sum {n} (λ v → f v * e v u) * e y u)
      ≈⟨ sum-cong-≋ {m} (λ u → *-distribʳ-sum {n} (e y u) (λ v → f v * e v u)) ⟩
    sum {m} (λ u → sum {n} (λ v → f v * e v u * e y u))
      ≈⟨ ∑-comm {m} {n} (λ u v → f v * e v u * e y u) ⟩
    sum {n} (λ v → sum {m} (λ u → f v * e v u * e y u))
      ≈⟨ sum-cong-≋ {n} (λ v → sum-cong-≋ {m} (λ u → trans (*-assoc _ _ _) (*-congˡ (sym (character v y u))))) ⟩
    sum {n} (λ v → sum {m} (λ u → f v * e (v ⊕ y) u))
      ≈⟨ sum-cong-≋ {n} (λ v → sym (*-distribˡ-sum {m} (f v) (e (v ⊕ y)))) ⟩
    sum {n} (λ v → f v * sum {m} (e (v ⊕ y)))
      ≈⟨ sum-cong-≋ {n} (λ v → trans (*-congˡ (orthogonal (v ⊕ y))) (sym (*-assoc _ _ _))) ⟩
    sum {n} (λ v → f v * ind (does ((v ⊕ y) ≟ 𝟎)) * (m × 1#))
      ≈⟨ sym (*-distribʳ-sum {n} (m × 1#) (λ v → f v * ind (does ((v ⊕ y) ≟ 𝟎)))) ⟩
    sum {n} (λ v → f v * ind (does ((v ⊕ y) ≟ 𝟎))) * (m × 1#)
      ≈⟨ *-congʳ (pick f y) ⟩
    f (⊖ y) * (m × 1#) ∎
