{-# OPTIONS --safe --without-K #-}
-- On ℤ/3, p = (1, 0, 0) convolved with q = (1/2, 1/2, 0) gives
-- (1/2, 1/2, 0): collision 1 drops to 1/2 (`before`, `after`), and the
-- gap identity holds by `collision-gap`.
module Algebra.ConvolutionCollisionExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered; square-nonneg)

_⊖_ : Fin 3 → Fin 3 → Fin 3
z ⊖ 0F = z
0F ⊖ 1F = 2F
1F ⊖ 1F = 0F
2F ⊖ 1F = 1F
0F ⊖ 2F = 1F
1F ⊖ 2F = 2F
2F ⊖ 2F = 0F

shift : ∀ y (f : Fin 3 → ℚ) → f (0F ⊖ y) + (f (1F ⊖ y) + (f (2F ⊖ y) + 0ℚ)) ≡ f 0F + (f 1F + (f 2F + 0ℚ))
shift 0F f = refl
shift 1F f = rotate (f 0F) (f 1F) (f 2F)
  where rotate : ∀ a b c → c + (a + (b + 0ℚ)) ≡ a + (b + (c + 0ℚ))
        rotate = solve-∀
shift 2F f = rotate (f 0F) (f 1F) (f 2F)
  where rotate : ∀ a b c → b + (c + (a + 0ℚ)) ≡ a + (b + (c + 0ℚ))
        rotate = solve-∀

open import Algebra.ConvolutionCollision QP.+-*-commutativeRing ordered square-nonneg _⊖_ shift

p q : Fin 3 → ℚ
p 0F = 1ℚ
p _ = 0ℚ
q 2F = 0ℚ
q _ = ½

before : collision p ≡ 1ℚ
before = refl

after : collision (conv p q) ≡ ½
after = refl
