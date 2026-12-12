{-# OPTIONS --safe --without-K #-}
-- G = [[4, 2], [2, 2]] = L·diag(4, 1)·Lᵀ with L = [[1, 0], [½, 1]] over ℚ,
-- so xᵀGx ≥ 0 for every x. The factorization identity is checked by refl.
module Matrix.LDLCertificateExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _≤_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Matrix.LDLCertificate QP.+-*-commutativeRing ordered square-nonneg
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)

two four : ℚ
two = 1ℚ ℚ.+ 1ℚ
four = two ℚ.+ two

G L : Fin 2 → Fin 2 → ℚ
G zero zero = four
G zero (suc zero) = two
G (suc zero) zero = two
G (suc zero) (suc zero) = two
L zero zero = 1ℚ
L zero (suc zero) = 0ℚ
L (suc zero) zero = ½
L (suc zero) (suc zero) = 1ℚ

d : Fin 2 → ℚ
d zero = four
d (suc zero) = 1ℚ

factor : ∀ i k → G i k ≡ sum (λ j → L i j ℚ.* d j ℚ.* L k j)
factor zero zero = refl
factor zero (suc zero) = refl
factor (suc zero) zero = refl
factor (suc zero) (suc zero) = refl

nonneg : ∀ x → 0ℚ ≤ form G x
nonneg = psd G L d factor d≥0
  where
  d≥0 : ∀ j → 0ℚ ≤ d j
  d≥0 zero = ℚ.*≤* (Data.Integer.Base.+≤+ Data.Nat.Base.z≤n)
    where import Data.Integer.Base; import Data.Nat.Base
  d≥0 (suc zero) = ℚ.*≤* (Data.Integer.Base.+≤+ Data.Nat.Base.z≤n)
    where import Data.Integer.Base; import Data.Nat.Base
