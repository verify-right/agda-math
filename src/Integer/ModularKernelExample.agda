{-# OPTIONS --safe --without-K #-}
-- A = [[2, 4], [6, 8]] has Smith form diag(2, 4) (det = −8). Over ℤ/8 the
-- equation A·x ≡ 0 has gcd(2,8)·gcd(4,8) = 2·4 = 8 solutions.
module Integer.ModularKernelExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Finite using (count; vectors)
open import Integer.ModularKernel 8

A : Fin 2 → Fin 2 → ℤ
A zero zero = + 2
A zero (suc zero) = + 4
A (suc zero) zero = + 6
A (suc zero) (suc zero) = + 8

solutions : count (vectors 8 2) (kernel? A) ≡ 8
solutions = refl

from-smith : count (vectors 8 2) (kernel? A) ≡ 8
from-smith = kernel-count A

-- Each pivot contributes gcd(dᵢ, 8): gcd(2, 8)·gcd(4, 8) = 2·4.
open import Data.Nat.GCD using (gcd)
pivot-2 : roots (+ 2) ≡ gcd 2 8
pivot-2 = roots-gcd 1
