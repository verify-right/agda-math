{-# OPTIONS --safe --without-K #-}
-- Over ℤ, G(x, y) = x − y on words of length 2 is alternating:
-- G(y, x) = −G(x, y) and G(x, x) = 0. So is its multiple 3·G, and
-- `adjacent-zero` evaluates it to 0 on (5, 5).
module Algebra.AlternatingExample where

open import Data.Integer.Base using (ℤ; +_; _-_; _*_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Unit.Polymorphic.Base using (tt)
open import Algebra.Alternating +-*-commutativeRing

G : Vec ℤ 2 → ℤ
G (x ∷ y ∷ []) = x - y

private
  swap : ∀ x y → x - y ≡ - (y - x)
  swap = solve-∀
  same : ∀ x → x - x ≡ + 0
  same = solve-∀

alternating : Alternating G
alternating = ((λ { x y [] → swap x y }) , (λ { x [] → same x })) , λ _ → tt , λ _ → tt

zero-at : + 3 * G (+ 5 ∷ + 5 ∷ []) ≡ + 0
zero-at = adjacent-zero {G = λ v → + 3 * G v} (alt-scale (+ 3) {G = G} alternating) (here (+ 5) [])
