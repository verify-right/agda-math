{-# OPTIONS --safe --without-K #-}
-- c = 5 + 3X + 2X² + 7X³ over ℕ: D²c(0) = 2!·2 = 4, D²c(1) = 2·3·7 = 42,
-- and the Hasse derivative H₂c(1) = C(3, 2)·7 = 21, with 42 = 2!·21.
module Algebra.HasseDerivativeExample where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.HasseDerivative (CommutativeSemiring.semiring NP.+-*-commutativeSemiring)

c : ℕ → ℕ
c 0 = 5
c 1 = 3
c 2 = 2
c 3 = 7
c _ = 0

at-zero : Dⁿ 2 c 0 ≡ 4
at-zero = refl

at-one : Dⁿ 2 c 1 ≡ 42
at-one = refl

hasse-one : hasse 2 c 1 ≡ 21
hasse-one = refl
