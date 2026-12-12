{-# OPTIONS --safe --without-K #-}
-- In ℤ[X]/(X³) with p = 1 + 2X + 3X², q = 4 + 5X:
-- p·q = 4 + 13X + 22X² + 15X³, so vec 3 (p·q) = (4, 13, 22), which is
-- the truncated Cauchy product of (1, 2, 3) and (4, 5, 0);
-- X·p has vector T(1, 2, 3) = (0, 1, 2) and X²·p has (0, 0, 1).
module Algebra.Polynomial.TruncatedVectorExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-isCommutativeRing)
open import Data.List.Base using (List; []; _∷_)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Polynomial.Base +-*-isCommutativeRing using (_*ₚ_; X)
open import Algebra.Polynomial.TruncatedRing +-*-isCommutativeRing using (Xpow)
open import Algebra.Polynomial.TruncatedVector +-*-isCommutativeRing

p q : List ℤ
p = + 1 ∷ + 2 ∷ + 3 ∷ []
q = + 4 ∷ + 5 ∷ []

product : vec 3 (p *ₚ q) ≡ + 4 V.∷ + 13 V.∷ + 22 V.∷ V.[]
product = refl

product-is-convolution : vec 3 (p *ₚ q) ≡ _
product-is-convolution = vec-* 3 p q

shift : vec 3 (X *ₚ p) ≡ + 0 V.∷ + 1 V.∷ + 2 V.∷ V.[]
shift = refl

shift² : vec 3 (Xpow 2 *ₚ p) ≡ + 0 V.∷ + 0 V.∷ + 1 V.∷ V.[]
shift² = refl
