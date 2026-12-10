{-# OPTIONS --safe --without-K #-}
-- ℚ × ℚ over ℚ (diagonal embedding) has the basis (1, 0), (0, 1). Packing
-- two tables of one variable and evaluating at r = ½ gives the pair of
-- the two evaluations (`packed`), as `pack-mle` predicts.
module Algebra.TowerPackingExample where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _+_; _*_; -_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Construct.DirectProduct using (commutativeRing)
open import Algebra.Morphism.Structures using (module RingMorphisms)
open import Algebra.Tower using (Basis)
open import Algebra.TowerPacking using (pack; pack-mle)
import Polynomial.Multilinear as Multilinear

ℚ² : CommutativeRing _ _
ℚ² = commutativeRing QP.+-*-commutativeRing QP.+-*-commutativeRing

diagonal : ℚ → ℚ × ℚ
diagonal x = x , x

hom : RingMorphisms.IsRingHomomorphism (CommutativeRing.rawRing QP.+-*-commutativeRing) (CommutativeRing.rawRing ℚ²) diagonal
hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = λ { refl → refl , refl } } ; homo = λ _ _ → refl , refl }
        ; ε-homo = refl , refl }
      ; *-homo = λ _ _ → refl , refl }
    ; 1#-homo = refl , refl }
  ; -‿homo = λ _ → refl , refl }

unit : Fin 2 → ℚ × ℚ
unit 0F = 1ℚ , 0ℚ
unit 1F = 0ℚ , 1ℚ

coord : ℚ × ℚ → Fin 2 → ℚ
coord (x , y) 0F = x
coord (x , y) 1F = y

basis : Basis QP.+-*-commutativeRing ℚ² diagonal 2
basis = record
  { vec = unit
  ; coord = coord
  ; coord-cong = λ { (e , _) 0F → e ; (_ , e) 1F → e }
  ; expand = λ { (x , y) → first x y , second x y }
  ; unique = λ { u 0F → first (u 0F) (u 1F) ; u 1F → second (u 0F) (u 1F) }
  }
  where
  first : ∀ x y → x * 1ℚ + (y * 0ℚ + 0ℚ) ≡ x
  first = solve-∀
  second : ∀ x y → x * 0ℚ + (y * 1ℚ + 0ℚ) ≡ y
  second = solve-∀

-- W₀ = (1, 3) and W₁ = (2, 0) as tables on {0,1}.
W : Fin 2 → Multilinear.Table QP.+-*-commutativeRing 1
W 0F (false ∷ []) = 1ℚ
W 0F (true ∷ []) = + 3 / 1
W 1F (false ∷ []) = + 2 / 1
W 1F (true ∷ []) = 0ℚ

-- MLE(W₀)(½) = 2 and MLE(W₁)(½) = 1.
packed : Multilinear.mle ℚ² (pack hom basis W) (diagonal ½ ∷ []) ≡ (+ 2 / 1 , 1ℚ)
packed = refl
