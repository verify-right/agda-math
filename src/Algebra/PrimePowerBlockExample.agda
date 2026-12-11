{-# OPTIONS --safe --without-K #-}
-- n = 3 = p^1, h = 1, A₁ = [1]. A residue x₀ + x₁X + x₂X² modulo X³ − 1 maps
-- to (x₀ − x₂, x₁ − x₂) modulo Φ₃ = X² + X + 1 and x₀ + x₁ + x₂ modulo X − 1.
-- After the block change of variables the map is id₂ ⊕ 3: A₃ ~ I₂ ⊕ 3·A₁,
-- matching the Smith diagonal [1, 1, 3] (Mahatab–Sampath, Theorem 2.6).
module Algebra.PrimePowerBlockExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-0-abelianGroup)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Algebra.PrimePowerBlock +-0-abelianGroup +-0-abelianGroup

A : ℤ → ℤ
A x = x

open Blocks A (λ e → e) (λ _ _ → refl)


-- The CRT map itself on x = 5 + 2X + 7X²: Φ₃-part (−2, −5), (X−1)-part 14.
crt-example : crt (+ 5 ∷ + 2 ∷ [] , + 7) ≡ (-[1+ 1 ] ∷ -[1+ 4 ] ∷ [] , + 14)
crt-example = refl

-- The conjugated map is the diagonal (b₀, b₁, z) ↦ (b₀, b₁, 3z).
diagonal-example :
  unshift (crt (shift (+ 4 ∷ -[1+ 0 ] ∷ [] , + 2))) ≡ (+ 4 ∷ -[1+ 0 ] ∷ [] , + 6)
diagonal-example = refl
