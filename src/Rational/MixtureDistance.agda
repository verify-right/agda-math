{-# OPTIONS --safe --without-K #-}
-- Distance of joint laws with a common history marginal.
--
-- If (Z, X) and (Z, Y) have the same law P of the history Z and
-- conditional laws p_z, q_z of the second coordinate, then
--   Σ_{z,x} |P(z)p_z(x) − P(z)q_z(x)| = Σ_z P(z)·Σ_x |p_z(x) − q_z(x)|
-- (`mixture`): the statistical distance of the joint laws is the
-- P-average of the conditional distances. In particular per-history bounds
-- δ(z) on the conditional distances give the bound Σ_z P(z)δ(z) (`bound`).
-- Source: ePrint 2025/1332, Sections 2–3; ePrint 2026/2880, Appendix D.1.
-- Related: agda-probability 5342b92, Probability/Distance.agda
--   (`conditional-view-bound`).
module Rational.MixtureDistance where

open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing QP.+-*-commutativeRing using (semiring; +-commutativeMonoid)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM

module _ {m n : ℕ} (P : Fin m → ℚ) (P-nonneg : ∀ z → 0ℚ ≤ P z) (p q : Fin m → Fin n → ℚ) where

  private
    Σ-cong : ∀ {k} {f g : Fin k → ℚ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
    Σ-cong {k} {f} {g} e = CM.sum-cong-≋ {k} {f} {g} e

    scale : ∀ z x → ∣ P z * p z x - P z * q z x ∣ ≡ P z * ∣ p z x - q z x ∣
    scale z x = trans (cong ∣_∣ (sym (factor (P z) (p z x) (q z x))))
      (trans (QP.∣p*q∣≡∣p∣*∣q∣ (P z) (p z x - q z x)) (cong (_* ∣ p z x - q z x ∣) (QP.0≤p⇒∣p∣≡p (P-nonneg z))))
      where
      open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:=_; _:*_; _:-_)
      factor : ∀ c a b → c * (a - b) ≡ c * a - c * b
      factor c a b = solve 3 (λ c a b → c :* (a :- b) := c :* a :- c :* b) refl c a b

  mixture : sum (λ z → sum (λ x → ∣ P z * p z x - P z * q z x ∣)) ≡ sum (λ z → P z * sum (λ x → ∣ p z x - q z x ∣))
  mixture = Σ-cong (λ z → trans (Σ-cong (scale z)) (sym (*-distribˡ-sum (P z) (λ x → ∣ p z x - q z x ∣))))

  bound : ∀ (δ : Fin m → ℚ) → (∀ z → sum (λ x → ∣ p z x - q z x ∣) ≤ δ z) →
    sum (λ z → sum (λ x → ∣ P z * p z x - P z * q z x ∣)) ≤ sum (λ z → P z * δ z)
  bound δ h = subst (_≤ sum (λ z → P z * δ z)) (sym mixture) (mono (λ z → QP.*-monoˡ-≤-nonNeg (P z) {{nonNegative (P-nonneg z)}} (h z)))
    where
    mono : ∀ {k} {f g : Fin k → ℚ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
    mono {Data.Nat.Base.zero} _ = QP.≤-refl
    mono {Data.Nat.Base.suc k} h = QP.+-mono-≤ (h Data.Fin.Base.zero) (mono (λ i → h (Data.Fin.Base.suc i)))
      where import Data.Fin.Base
    import Data.Nat.Base
