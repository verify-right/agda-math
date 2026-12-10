{-# OPTIONS --safe --without-K #-}
-- Hadamard's inequality over ℚ, with the Gram–Schmidt step computed.
--
-- Rows x = (1, 0, 2) and y = (0, 1, 3): ‖x‖² = 5, ‖y‖² = 10, ⟨y, x⟩ = 6.
-- The projection coefficient is c = −6/5, so y′ = y + c·x = (−6/5, 1, 3/5),
-- with ⟨y′, x⟩ = 0 and ‖y′‖² = 14/5 ≤ 10. The Gram determinant is
-- ‖x‖²·‖y′‖² = 14 ≤ 50 = ‖x‖²‖y‖².
-- For the square matrix A = [[1, 2], [3, 4]], det(A)² = 4 ≤ 5·25 = 125.
module Matrix.HadamardExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Data.Product.Base using (proj₁; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _≤_; 1/_; ≢-nonZero; _*_)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Data.Product.Base using (Σ)
open import Data.Sum.Base using (_⊎_)

zero-or-unit : ∀ p → p ≡ 0ℚ ⊎ Σ ℚ (λ q → p * q ≡ 1ℚ)
zero-or-unit p with p QP.≟ 0ℚ
... | yes e = inj₁ e
... | no ne = inj₂ (1/_ p {{≢-nonZero ne}} , QP.*-inverseʳ p {{≢-nonZero ne}})

open import Matrix.HadamardField QP.+-*-commutativeRing ordered square-nonneg QP.≤-antisym zero-or-unit
open import Matrix.Determinant QP.+-*-commutativeRing using (det; Row)

x y : Row 3
x zero = + 1 / 1
x (suc zero) = 0ℚ
x (suc (suc zero)) = + 2 / 1
y zero = 0ℚ
y (suc zero) = 1ℚ
y (suc (suc zero)) = + 3 / 1

coefficient : proj₁ (projection x y) ≡ -[1+ 5 ] / 5
coefficient = refl

y′ : Row 3
y′ l = y l Data.Rational.Base.+ proj₁ (projection x y) * x l
  where import Data.Rational.Base

orthogonal : dot y′ x ≡ 0ℚ
orthogonal = refl

shorter : dot y′ y′ ≡ + 14 / 5
shorter = refl

rows : Vec (Row 3) 2
rows = x ∷ y ∷ []

gram-value : det (Gram rows) ≡ + 14 / 1
gram-value = refl

norms-value : norms rows ≡ + 50 / 1
norms-value = refl

gram-bound : det (Gram rows) ≤ norms rows
gram-bound = hadamard-gram projection rows

A : Fin 2 → Fin 2 → ℚ
A zero zero = 1ℚ
A zero (suc zero) = + 2 / 1
A (suc zero) zero = + 3 / 1
A (suc zero) (suc zero) = + 4 / 1

square-value : det A * det A ≡ + 4 / 1
square-value = refl

bound-value : norms (tabulate A) ≡ + 125 / 1
bound-value = refl

bound : det A * det A ≤ norms (tabulate A)
bound = hadamard projection A
