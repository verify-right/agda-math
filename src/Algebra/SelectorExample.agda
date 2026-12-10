{-# OPTIONS --safe --without-K #-}
-- A = ℤ³ (pointwise), ηⱼ = evaluation at j, x = (0, 1, 2), t = 1:
-- D₁ = (1 − 0)(1 − 2) = −1, so C = 5 needs c = −5, and
-- q = (0, 5, 0).
module Algebra.SelectorExample where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Construct.Pointwise using (commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Algebra.Morphism.Structures using (module RingMorphisms)

A : CommutativeRing _ _
A = commutativeRing (Fin 3) +-*-commutativeRing

open RingMorphisms (CommutativeRing.rawRing A) (CommutativeRing.rawRing +-*-commutativeRing)
  using (IsRingHomomorphism)

η : Fin 3 → (Fin 3 → ℤ) → ℤ
η j f = f j

hom : ∀ j → IsRingHomomorphism (η j)
hom j = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ e → e j }
          ; homo = λ _ _ → refl }
        ; ε-homo = refl }
      ; *-homo = λ _ _ → refl }
    ; 1#-homo = refl }
  ; -‿homo = λ _ → refl }

open import Algebra.Selector A +-*-commutativeRing

x : Fin 3 → ℤ
x j = + toℕ j

q : Fin 3 → ℤ
q = select η hom (λ r _ → r) (λ _ _ → refl) x (suc zero) -[1+ 4 ]

values : q zero ≡ + 0
values = refl

value-t : q (suc zero) ≡ + 5
value-t = refl

value-2 : q (suc (suc zero)) ≡ + 0
value-2 = refl

divisor : D η hom (λ r _ → r) (λ _ _ → refl) x (suc zero) ≡ -[1+ 0 ]
divisor = refl
