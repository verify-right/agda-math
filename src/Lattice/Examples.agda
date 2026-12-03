{-# OPTIONS --safe --without-K #-}
-- Gram–Schmidt over ℚ, computed by refl.
module Lattice.Examples where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; ½; -½)
open import Data.Product.Base using (_,′_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.Rational

-- b₀ = (1, 1), b₁ = (1, 0): b*₁ = (½, -½), μ₁₀ = ½.
B₂ : Fin 2 → Fin 2 → ℚ
B₂ zero zero = + 1 / 1
B₂ zero (suc zero) = + 1 / 1
B₂ (suc zero) zero = + 1 / 1
B₂ (suc zero) (suc zero) = 0ℚ

star₂ : (gram-schmidt B₂ (suc zero) zero ,′ gram-schmidt B₂ (suc zero) (suc zero)) ≡ (½ ,′ -½)
star₂ = refl

μ₂ : μ B₂ (suc zero) zero ≡ ½
μ₂ = refl

-- ‖b*₀‖²·‖b*₁‖² = 2 · ½ = 1 = det(B)².
covolume₂ : covolume² B₂ ≡ + 1 / 1
covolume₂ = refl

-- A 3×3 integer basis with det = -3, so the squared covolume is 9.
B₃ : Fin 3 → Fin 3 → ℚ
B₃ = embed M
  where
  M : Fin 3 → Fin 3 → _
  M zero zero = + 1
  M zero (suc zero) = + 1
  M zero (suc (suc zero)) = + 1
  M (suc zero) zero = -[1+ 0 ]
  M (suc zero) (suc zero) = + 0
  M (suc zero) (suc (suc zero)) = + 2
  M (suc (suc zero)) zero = + 3
  M (suc (suc zero)) (suc zero) = + 5
  M (suc (suc zero)) (suc (suc zero)) = + 6

orthogonal₃ : (⟨ gram-schmidt B₃ zero , gram-schmidt B₃ (suc (suc zero)) ⟩
            ,′ ⟨ gram-schmidt B₃ (suc zero) , gram-schmidt B₃ (suc (suc zero)) ⟩) ≡ (0ℚ ,′ 0ℚ)
orthogonal₃ = refl

covolume₃ : covolume² B₃ ≡ + 9 / 1
covolume₃ = refl

-- A dependent family: b₁ = 2·b₀ gives b*₁ = 0 and squared covolume 0.
D₂ : Fin 2 → Fin 2 → ℚ
D₂ zero zero = + 1 / 1
D₂ zero (suc zero) = + 2 / 1
D₂ (suc zero) zero = + 2 / 1
D₂ (suc zero) (suc zero) = + 4 / 1

dependent : (gram-schmidt D₂ (suc zero) zero ,′ gram-schmidt D₂ (suc zero) (suc zero) ,′ covolume² D₂) ≡ (0ℚ ,′ 0ℚ ,′ 0ℚ)
dependent = refl
