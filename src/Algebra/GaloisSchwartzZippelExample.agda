{-# OPTIONS --safe --without-K #-}
-- ℤ/4 → 𝔽₂, f(x, y) = x·y + 2 on the points {0, 1} (distinct residues).
-- f has no zeros in ℤ/4 on this grid, but φ(f) = xy vanishes at 3 of the 4
-- points, and 2·3 = 6 ≤ 2·1·2² = 8.
module Algebra.GaloisSchwartzZippelExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (_≤_; _*_)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; _∷_; []; map)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
import Data.List.Relation.Unary.All as A
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Algebra.ReductionRootBoundExample using (Z4; F2; φ; φ-+; φ-*; domain)
open import Algebra.GaloisSchwartzZippel Z4 F2 _≟_ domain φ (cong φ) φ-+ φ-* refl

-- Coefficients in x: f₀(y) = 2, f₁(y) = y.
f : MPoly 2 1
f = poly (poly (const 2F V.∷ const 0F V.∷ V.[]) V.∷ poly (const 0F V.∷ const 1F V.∷ V.[]) V.∷ V.[])

pts : List (Fin 4)
pts = 0F ∷ 1F ∷ []

three : nulls (evalM f) (grid pts 2) ≡ 3
three = refl

bound : 2 * 3 ≤ 8
bound = schwartz-zippel 2 f (λ { (_ , ((_ , (() , _)) , _)) }) pts (((λ ()) A.∷ A.[]) ∷ A.[] ∷ [])
