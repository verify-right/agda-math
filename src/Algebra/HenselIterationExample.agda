{-# OPTIONS --safe --without-K #-}
-- Iterated lifting over ℤ with π = 5 and the fixed inverse V = [[3, 0], [−6, 1]]
-- of J(1, 2) = [[2, 0], [2, 1]] modulo 5, for F = (x² − 6, x·y − 2).
-- From a = (1, 2) (F(a) = 5·(−1, 0)) two steps give (−734, 1922), a common
-- zero modulo 5³: F(−734, 1922) = (538750, −1410750) = 125·(4310, −11286).
module Algebra.HenselIterationExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
open import Data.Integer.Properties using (+-*-isCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
import Data.Vec.Base as V
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Certificate.Macaulay +-*-isCommutativeRing using (SPoly; evalS)
open import Algebra.HenselIteration +-*-isCommutativeRing

F : Fin 2 → SPoly 2
F 0F = (+ 1 , 2 V.∷ 0 V.∷ V.[]) ∷ (-[1+ 5 ] , 0 V.∷ 0 V.∷ V.[]) ∷ []
F 1F = (+ 1 , 1 V.∷ 1 V.∷ V.[]) ∷ (-[1+ 1 ] , 0 V.∷ 0 V.∷ V.[]) ∷ []

Vinv : Fin 2 → Fin 2 → ℤ
Vinv 0F 0F = + 3
Vinv 0F 1F = + 0
Vinv 1F 0F = -[1+ 5 ]
Vinv 1F 1F = + 1

open Lifting F (+ 5) Vinv

start : Approx 0
start = record
  { point = + 1 V.∷ + 2 V.∷ V.[]
  ; residual = λ { 0F _ → -[1+ 0 ] ; 1F _ → + 0 }
  ; error = λ { 0F 0F → + 1 ; _ _ → + 0 }
  ; root = λ { 0F → refl ; 1F → refl }
  ; unit = λ { 0F 0F → refl ; 0F 1F → refl ; 1F 0F → refl ; 1F 1F → refl }
  }

two-steps : point (iterate 2 start) ≡ -[1+ 733 ] V.∷ + 1922 V.∷ V.[]
two-steps = refl

values : List ℤ
values = evalS (F 0F) (point (iterate 2 start)) ∷ evalS (F 1F) (point (iterate 2 start)) ∷ []

values≡ : values ≡ + 538750 ∷ -[1+ 1410749 ] ∷ []
values≡ = refl

-- The theorem: F(point) = 5³·residual.
root₃ : ∀ i → evalS (F i) (point (iterate 2 start)) ≡ pow (+ 5) 3 * residual (iterate 2 start) i Data.Fin.Base.zero
root₃ = root (iterate 2 start)
