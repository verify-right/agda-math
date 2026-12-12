{-# OPTIONS --safe --without-K #-}
-- Schwartz–Zippel over 𝔽₃ for f(x, y) = x·y (k = 2, degree ≤ 1 in each
-- variable) on the full grid S² with S = 𝔽₃: f vanishes at the 5 points
-- with x = 0 or y = 0, and 3·5 = 15 ≤ 2·1·3² = 18. The bound is nearly
-- tight here: 5/9 against 2/3.
module Algebra.SchwartzZippelExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (_≤_; _*_; s≤s; z≤n)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
import Data.Vec.Base as V
import Data.List.Relation.Unary.All as A
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

F3 : CommutativeRing _ _
F3 = ring (modular 2) (from-yes (laws? (modular 2)))
open CommutativeRing F3 using (0#) renaming (_*_ to _·_)

domain : ∀ a b → a · b ≡ 0# → a ≡ 0# ⊎ b ≡ 0#
domain 0F _ _ = inj₁ refl
domain 1F 0F _ = inj₂ refl
domain 2F 0F _ = inj₂ refl
domain 1F 1F () ; domain 1F 2F () ; domain 2F 1F () ; domain 2F 2F ()

open import Algebra.SchwartzZippel F3 _≟_ domain

-- Coefficients in x: f₀(y) = 0 and f₁(y) = y.
xy : MPoly 2 1
xy = poly (poly (const 0F V.∷ const 0F V.∷ V.[]) V.∷ poly (const 0F V.∷ const 1F V.∷ V.[]) V.∷ V.[])

S : List (Fin 3)
S = 0F ∷ 1F ∷ 2F ∷ []

five-zeros : zeros (evalM xy) (grid S 2) ≡ 5
five-zeros = refl

bound : 3 * 5 ≤ 18
bound = schwartz-zippel 2 xy (λ { (_ , ((_ , (() , _)) , _)) }) S
  (((λ ()) A.∷ (λ ()) A.∷ A.[]) ∷ ((λ ()) A.∷ A.[]) ∷ A.[] ∷ [])

-- Degree 1 < |S| = 3, so xy has a nonzero point of S², found constructively.
point : nonzero-point 2 xy (λ { (_ , ((_ , (() , _)) , _)) }) S
  (((λ ()) A.∷ (λ ()) A.∷ A.[]) ∷ ((λ ()) A.∷ A.[]) ∷ A.[] ∷ []) (s≤s (s≤s z≤n)) .proj₁ ≡ 1F V.∷ 1F V.∷ V.[]
point = refl
