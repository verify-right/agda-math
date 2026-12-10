{-# OPTIONS --safe --without-K #-}
-- A determinant forced to vanish by divisibility and size.
--
-- A has rows (1, 2, 3), (4, 5, 6), (7, 8, 9). Its row norms are
-- 14, 77, 194, so det(A)² ≤ 14·77·194 = 209132 (`bound`). With N = 458,
-- N² = 209764 exceeds that, so det A = 0 follows from 458 ∣ det A alone.
-- Here the divisibility certificate is supplied directly from det A = 0;
-- `det-value` confirms it by computation.
module Matrix.VanishingCertificateExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (tabulate)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; _≤_; _<_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Divisibility using (_∣_)
open import Data.Nat.Divisibility using (_∣0)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.IntegerRational using (ordered; square-nonneg)
import Matrix.Hadamard ℤP.+-*-commutativeRing ordered square-nonneg as HZ
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det; Row)
open import Matrix.VanishingCertificate

A : Fin 3 → Row 3
A i j = + (3 Data.Nat.Base.* toℕ i Data.Nat.Base.+ toℕ j Data.Nat.Base.+ 1)
  where
  import Data.Nat.Base
  open import Data.Fin.Base using (toℕ)

norms-value : HZ.norms (tabulate A) ≡ + 209132
norms-value = refl

det-value : det A ≡ 0ℤ
det-value = refl

bound : det A * det A ≤ HZ.norms (tabulate A)
bound = hadamard-ℤ A

small : HZ.norms (tabulate A) < + 458 * + 458
small = from-yes (HZ.norms (tabulate A) ℤP.<? + 458 * + 458)

theorem : det A ≡ 0ℤ
theorem = vanishing {N = + 458} A (Relation.Binary.PropositionalEquality.subst (λ z → + 458 ∣ z) (Relation.Binary.PropositionalEquality.sym det-value) (458 ∣0)) small
  where import Relation.Binary.PropositionalEquality
