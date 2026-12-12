{-# OPTIONS --safe --without-K #-}
-- One Jacobian lifting step over ℤ with π = 5, q = 5 (q′ = 1).
-- F = (x² − 6, x·y − 2), a = (1, 2): F(a) = (−5, 0) = 5·t, t = (−1, 0).
-- J(a) = [[2, 0], [2, 1]] and V = [[3, 0], [−6, 1]] give
-- J·V = I + 5·W, W = [[1, 0], [0, 0]]. The step h = −V·t = (3, −6) moves a
-- to (16, −28), and F(16, −28) = (250, −450) = 25·(10, −18).
module Algebra.HenselSystemExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Properties using (+-*-isCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
import Data.Vec.Base as V
open V using (Vec)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Certificate.Macaulay +-*-isCommutativeRing using (SPoly; evalS)
open import Algebra.HenselSystem +-*-isCommutativeRing

F : Fin 2 → SPoly 2
F 0F = (+ 1 , 2 V.∷ 0 V.∷ V.[]) ∷ (-[1+ 5 ] , 0 V.∷ 0 V.∷ V.[]) ∷ []
F 1F = (+ 1 , 1 V.∷ 1 V.∷ V.[]) ∷ (-[1+ 1 ] , 0 V.∷ 0 V.∷ V.[]) ∷ []

a : Vec ℤ 2
a = + 1 V.∷ + 2 V.∷ V.[]

open System F a (+ 5) (+ 1)

t : Fin 2 → Fin 1 → ℤ
t 0F _ = -[1+ 0 ]
t 1F _ = + 0

V W : Fin 2 → Fin 2 → ℤ
V 0F 0F = + 3
V 0F 1F = + 0
V 1F 0F = -[1+ 5 ]
V 1F 1F = + 1
W 0F 0F = + 1
W _ _ = + 0

jacobian : List ℤ
jacobian = J 0F 0F ∷ J 0F 1F ∷ J 1F 0F ∷ J 1F 1F ∷ []

jacobian≡ : jacobian ≡ + 2 ∷ + 0 ∷ + 2 ∷ + 1 ∷ []
jacobian≡ = refl

lifted : shift a (correction t V W) ≡ + 16 V.∷ -[1+ 27 ] V.∷ V.[]
lifted = refl

witnesses : List ℤ
witnesses = witness t V W 0F ∷ witness t V W 1F ∷ []

witnesses≡ : witnesses ≡ + 10 ∷ -[1+ 17 ] ∷ []
witnesses≡ = refl

-- The theorem, instantiated: F(a + 5h) = 25·witness.
root : ∀ i → evalS (F i) (shift a (correction t V W)) ≡ (+ 5 * + 5) * witness t V W i
root = lift t V W (λ { 0F → refl ; 1F → refl })
  (λ { 0F 0F → refl ; 0F 1F → refl ; 1F 0F → refl ; 1F 1F → refl })
