{-# OPTIONS --safe --without-K #-}
-- The recursive CRT map over ℤ agrees with the monic remainders of
-- `NumberTheory.PrimePowerRemaindersExample`, and `diagonal-step` shows the
-- diagonal form.
module NumberTheory.PrimePowerCRTExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-0-abelianGroup)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import NumberTheory.PrimePowerCRT as CRT

-- p = 2, n = 4: residues mod Φ₄ = 1 + X², Φ₂ = X + 1, Φ₁ = X − 1.
module Four where
  open CRT +-0-abelianGroup 1

  four : CRTLevel.crt (level 2) (+ 3 ∷ + 1 ∷ + 4 ∷ + 1 ∷ [])
       ≡ ((-[1+ 0 ] ∷ + 0 ∷ []) ∷ [] , ((+ 5 ∷ []) ∷ [] , + 9 ∷ []))
  four = refl

  -- Diagonal form at e = 1: blocks b = [2, −1], z = [1, 3].
  diagonal = diagonal-step 1 ((+ 2 ∷ -[1+ 0 ] ∷ []) ∷ [] , + 1 ∷ + 3 ∷ [])

-- p = 3, n = 9: residues mod Φ₉, Φ₃, Φ₁.
module Nine where
  open CRT +-0-abelianGroup 2

  nine : CRTLevel.crt (level 2) (+ 1 ∷ + 2 ∷ + 3 ∷ + 4 ∷ + 5 ∷ + 6 ∷ + 7 ∷ + 8 ∷ + 9 ∷ [])
       ≡ ((-[1+ 5 ] ∷ -[1+ 5 ] ∷ -[1+ 5 ] ∷ []) ∷ (-[1+ 2 ] ∷ -[1+ 2 ] ∷ -[1+ 2 ] ∷ []) ∷ [] ,
          ((-[1+ 5 ] ∷ []) ∷ (-[1+ 2 ] ∷ []) ∷ [] , + 45 ∷ []))
  nine = refl
