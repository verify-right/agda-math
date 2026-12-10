{-# OPTIONS --safe --without-K #-}
-- Over ℚ with K = 6: x = (1/3, −1/2), so K·x = (2, −3), enclosed in
-- [1, 3] and [−4, −2]. For a = (2, −1): Σ low = 2 + 2 = 4, Σ high = 6 + 4
-- = 10, and the checker accepts the bounds [4, 10] for K·Σaᵢxᵢ = 7.
module Certificate.IntervalSumExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ; _/_; _≤_; _*_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Data.Bool.Base using (true)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Algebra.RationalOrder using (ordered; total)
open import Certificate.IntervalSum QP.+-*-commutativeRing ordered QP._≤?_

K : ℚ
K = + 6 / 1

a x lo hi : Fin 2 → ℚ
a zero = + 2 / 1
a (suc zero) = -[1+ 0 ] / 1
x zero = + 1 / 3
x (suc zero) = -[1+ 0 ] / 2
lo zero = + 1 / 1
lo (suc zero) = -[1+ 3 ] / 1
hi zero = + 3 / 1
hi (suc zero) = -[1+ 1 ] / 1

-- Concrete rational inequalities, decided by computation.
decided : ∀ {p q} {_ : True (p QP.≤? q)} → p ≤ q
decided {p} {q} {t} = toWitness t

enclosed : ∀ i → Enclosed K (x i) (lo i) (hi i)
enclosed zero = decided , decided
enclosed (suc zero) = decided , decided

accepted : check total a lo hi (+ 4 / 1) (+ 10 / 1) ≡ true
accepted = refl

bounds : + 4 / 1 ≤ K * sum (λ i → a i * x i) × K * sum (λ i → a i * x i) ≤ + 10 / 1
bounds = check-sound total K a x lo hi (+ 4 / 1) (+ 10 / 1) refl enclosed
