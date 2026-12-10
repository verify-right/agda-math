{-# OPTIONS --safe --without-K #-}
-- Over ℤ on the box {0, 1}²: w = p − q moves unit mass from (0, 0) to
-- (1, 1). For F(x, y) = xy (both increments g(0) = 0, g(1) = 1) both
-- sides of `iterated-abel` equal 1; the only nonzero term on the right is
-- H(1, 1) = w(1, 1) = 1.
module Algebra.IteratedAbelExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeSemiring)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.IteratedAbel +-*-commutativeSemiring 2
open import Data.Integer.Base using (_*_)

w : Vec ℕ 2 → ℤ
w (0 ∷ 0 ∷ []) = -[1+ 0 ]
w (1 ∷ 1 ∷ []) = + 1
w _ = + 0

g : ℕ → ℤ
g 0 = + 0
g _ = + 1

gs : Vec (ℕ → ℤ) 2
gs = g ∷ g ∷ []

left : box 2 (λ x → w x * accumulated gs x) ≡ + 1
left = refl

right : box 2 (λ k → increments gs k * H 2 w k) ≡ + 1
right = refl

tail-11 : H 2 w (1 ∷ 1 ∷ []) ≡ + 1
tail-11 = refl
