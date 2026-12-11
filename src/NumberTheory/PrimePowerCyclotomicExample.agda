{-# OPTIONS --safe --without-K #-}
-- Cyclotomic residues of the original polynomial, and their decoding.
-- p = 2: 3 + X + 4X² + X³ ↦ (mod Φ₄: [−1, 0]; mod Φ₂: [5]; mod X − 1: [9]).
-- p = 3: 1 + 2X + ⋯ + 9X⁸ ↦ (mod Φ₉: [−6,−6,−6,−3,−3,−3]; mod Φ₃: [−6,−3]; mod X − 1: [45]).
module NumberTheory.PrimePowerCyclotomicExample where

open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Product.Base
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import NumberTheory.PrimePowerCyclotomic as C

module Two where
  open C 1

  four : residues 2 (+ 3 ∷ + 1 ∷ + 4 ∷ + 1 ∷ []) ≡ ((-[1+ 0 ] ∷ + 0 ∷ []) ∷ [] , ((+ 5 ∷ []) ∷ [] , + 9 ∷ []))
  four = refl

  solution : ∀ e {y} → Dec (Data.Product.Base.Σ (Vec ℤ (N e)) (λ w → residues e w ≡ y)) → Maybe (Vec ℤ (N e))
  solution _ (yes (w , _)) = just w
  solution _ (no _) = nothing

  decoded : solution 2 (decode-residues 2 ((-[1+ 0 ] ∷ + 0 ∷ []) ∷ [] , ((+ 5 ∷ []) ∷ [] , + 9 ∷ [])))
          ≡ just (+ 3 ∷ + 1 ∷ + 4 ∷ + 1 ∷ [])
  decoded = refl

  not-residues : isYes (decode-residues 2 ((-[1+ 0 ] ∷ + 0 ∷ []) ∷ [] , ((+ 5 ∷ []) ∷ [] , + 8 ∷ []))) ≡ false
  not-residues = refl

module Three where
  open C 2

  nine : residues 2 (+ 1 ∷ + 2 ∷ + 3 ∷ + 4 ∷ + 5 ∷ + 6 ∷ + 7 ∷ + 8 ∷ + 9 ∷ [])
       ≡ ((-[1+ 5 ] ∷ -[1+ 5 ] ∷ -[1+ 5 ] ∷ []) ∷ (-[1+ 2 ] ∷ -[1+ 2 ] ∷ -[1+ 2 ] ∷ []) ∷ [] ,
          ((-[1+ 5 ] ∷ []) ∷ (-[1+ 2 ] ∷ []) ∷ [] , + 45 ∷ []))
  nine = refl
