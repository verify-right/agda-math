{-# OPTIONS --safe --without-K #-}
-- Newton–Hensel over ℤ for F = (x² − 6, x·y − 2) from a = (1, 2), q = 5,
-- V = [[3, 0], [−6, 1]], W = [[1, 0], [0, 0]] (J(a)·V = I + 5·W).
-- Two steps give the modulus 5⁴ = 625 and the point (70516, −192328), with
-- F(70516, −192328) = (4972506250, −13562201250), both divisible by 625.
module Algebra.HenselNewtonExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
open import Data.Integer.Properties using (+-*-isCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
import Data.Vec.Base as V
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Certificate.Macaulay +-*-isCommutativeRing using (SPoly; evalS)
open import Algebra.HenselNewton +-*-isCommutativeRing

F : Fin 2 → SPoly 2
F 0F = (+ 1 , 2 V.∷ 0 V.∷ V.[]) ∷ (-[1+ 5 ] , 0 V.∷ 0 V.∷ V.[]) ∷ []
F 1F = (+ 1 , 1 V.∷ 1 V.∷ V.[]) ∷ (-[1+ 1 ] , 0 V.∷ 0 V.∷ V.[]) ∷ []

open Newton F

start : Approx
start = record
  { point = + 1 V.∷ + 2 V.∷ V.[]
  ; modulus = + 5
  ; residual = λ { 0F _ → -[1+ 0 ] ; 1F _ → + 0 }
  ; inv = λ { 0F 0F → + 3 ; 0F 1F → + 0 ; 1F 0F → -[1+ 5 ] ; 1F 1F → + 1 }
  ; error = λ { 0F 0F → + 1 ; _ _ → + 0 }
  ; root = λ { 0F → refl ; 1F → refl }
  ; unit = λ { 0F 0F → refl ; 0F 1F → refl ; 1F 0F → refl ; 1F 1F → refl }
  }

modulus₂ : modulus (iterate 2 start) ≡ + 625
modulus₂ = refl

point₂ : point (iterate 2 start) ≡ + 70516 V.∷ -[1+ 192327 ] V.∷ V.[]
point₂ = refl

values : List ℤ
values = evalS (F 0F) (point (iterate 2 start)) ∷ evalS (F 1F) (point (iterate 2 start)) ∷ []

values≡ : values ≡ + 4972506250 ∷ -[1+ 13562201249 ] ∷ []
values≡ = refl
