{-# OPTIONS --safe --without-K #-}
-- Nodes 0, 1, 2 over ℚ: the weights 1/∏_{j≠i}(xᵢ − xⱼ) are 1/2, −1, 1/2.
-- For F = X² + 3X + 5: F(0)/2 − F(1) + F(2)/2 = 5/2 − 9 + 15/2 = 1, the
-- leading coefficient. With the extra node 3:
-- Σᵢ F(xᵢ)wᵢ/(xᵢ − 3) = −5/6 + 9/2 − 15/2 = −23/6 = −F(3)/(3·2·1).
module Algebra.ResidueSumExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Algebra.ResidueSum QP.+-*-commutativeRing

x : Fin 3 → ℚ
x zero = 0ℚ
x (suc zero) = 1ℚ
x (suc (suc zero)) = + 2 / 1

ι : Fin 3 → Fin 3 → ℚ
ι zero (suc zero) = -[1+ 0 ] / 1
ι zero (suc (suc zero)) = -[1+ 0 ] / 2
ι (suc zero) zero = 1ℚ
ι (suc zero) (suc (suc zero)) = -[1+ 0 ] / 1
ι (suc (suc zero)) zero = + 1 / 2
ι (suc (suc zero)) (suc zero) = 1ℚ
ι _ _ = 0ℚ

inv : Inverses x ι
inv zero zero ne with () ← ne refl
inv zero (suc zero) _ = refl
inv zero (suc (suc zero)) _ = refl
inv (suc zero) zero _ = refl
inv (suc zero) (suc zero) ne with () ← ne refl
inv (suc zero) (suc (suc zero)) _ = refl
inv (suc (suc zero)) zero _ = refl
inv (suc (suc zero)) (suc zero) _ = refl
inv (suc (suc zero)) (suc (suc zero)) ne with () ← ne refl

-- F = 5 + 3X + X².
c : ℕ → ℚ
c 0 = + 5 / 1
c 1 = + 3 / 1
c _ = 1ℚ

weights : weight ι zero ≡ + 1 / 2
weights = refl

top : sum (λ i → eval c 2 (x i) * weight ι i) ≡ 1ℚ
top = residue-top x ι inv c

a b : Fin 3 → ℚ
a zero = -[1+ 0 ] / 3
a (suc zero) = -[1+ 0 ] / 2
a (suc (suc zero)) = -[1+ 0 ] / 1
b zero = + 1 / 3
b (suc zero) = + 1 / 2
b (suc (suc zero)) = 1ℚ

extra : sum (λ i → eval c 2 (x i) * (a i * weight ι i)) ≡ -[1+ 22 ] / 6
extra = residue-extra x ι inv c (+ 3 / 1) a b
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })
