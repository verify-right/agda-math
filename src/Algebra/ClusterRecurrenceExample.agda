{-# OPTIONS --safe --without-K #-}
-- Clusters of size 1 only, D₁ = 1/2: the exponential coefficients are
-- c_j = (1/2)^j / j!, i.e. 1, 1/2, 1/8, 1/48. They satisfy the
-- supersolution condition up to J = 3 (`super`, checked by computation),
-- so any moment sequence with S₀ ≤ 1 and the rooted recurrence up to
-- J = 3 is bounded by them (`bounded`).
module Algebra.ClusterRecurrenceExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _/_; _≤_; _<_; _+_; _*_; positive)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (refl)
open import Probability.Rational using (ordered)
open import Algebra.ClusterRecurrence QP.+-*-commutativeRing ordered

D : ℕ → ℚ
D 1 = ½
D _ = 0ℚ

c : ℕ → ℚ
c 0 = 1ℚ
c 1 = ½
c 2 = + 1 / 8
c 3 = + 1 / 48
c _ = 0ℚ

ι-nonneg : ∀ n → 0ℚ ≤ ι n
ι-nonneg zero = QP.≤-refl
ι-nonneg (suc n) = QP.≤-trans (QP.≤-reflexive refl) (QP.+-mono-≤ (QP.nonNegative⁻¹ 1ℚ) (ι-nonneg n))

ι-pos : ∀ n → 0ℚ < ι (suc n)
ι-pos n = QP.<-≤-trans (QP.positive⁻¹ 1ℚ) (QP.≤-trans (QP.≤-reflexive (Relation.Binary.PropositionalEquality.sym (QP.+-identityʳ 1ℚ))) (QP.+-monoʳ-≤ 1ℚ (ι-nonneg n)))
  where import Relation.Binary.PropositionalEquality

cancel : ∀ j {x y} → ι (suc j) * x ≤ ι (suc j) * y → x ≤ y
cancel j = QP.*-cancelˡ-≤-pos (ι (suc j)) {{positive (ι-pos j)}}

D-nonneg : ∀ s → 0ℚ ≤ D s
D-nonneg 0 = QP.≤-refl
D-nonneg 1 = QP.nonNegative⁻¹ ½
D-nonneg (suc (suc s)) = QP.≤-refl

super : ∀ j → suc j ℕ.≤ 3 → cluster D c (suc j) ≤ ι (suc j) * c (suc j)
super 0 _ = QP.≤-refl
super 1 _ = QP.≤-refl
super 2 _ = QP.≤-refl
super (suc (suc (suc j))) (ℕ.s≤s (ℕ.s≤s (ℕ.s≤s ())))

bounded : ∀ (S : ℕ → ℚ) → S 0 ≤ 1ℚ →
  (∀ j → suc j ℕ.≤ 3 → ι (suc j) * S (suc j) ≤ cluster D S (suc j)) →
  ∀ k → k ℕ.≤ 3 → S k ≤ c k
bounded S base rooted = comparison-upto D S c D-nonneg cancel ι-nonneg 3 base rooted super
