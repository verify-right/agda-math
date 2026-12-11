{-# OPTIONS --safe --without-K #-}
-- Decoding prime-power CRT residues over ℤ.
--
-- p = 2, n = 4: the residues of 3 + X + 4X² + X³ decode back to it.
--   Changing the X − 1 residue 9 to 8: at level 1, t = 8 − 5 = 3 is odd → no.
--   Changing the Φ₄ block to [−1, 1]: t = [7,2] − [−1,1] = [8,1], 1 odd → no.
-- p = 3, n = 9: the residues of 1 + 2X + ⋯ + 9X⁸ decode back to it;
--   changing 45 to 44 gives t = 44 − (−9) = 53, not divisible by 3 → no.
module NumberTheory.PrimePowerCRTDecoderExample where

open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Product.Base using (_,_; proj₁)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import NumberTheory.PrimePowerCRTDecoder as D

module Two where
  open D 1

  solution : ∀ e {y} → Dec (Solution e y) → Maybe (Vec ℤ (N e))
  solution _ (yes (w , _)) = just w
  solution _ (no _) = nothing

  residues : Res 2
  residues = (-[1+ 0 ] ∷ + 0 ∷ []) ∷ [] , ((+ 5 ∷ []) ∷ [] , + 9 ∷ [])

  reconstruct : solution 2 (decode 2 residues) ≡ just (+ 3 ∷ + 1 ∷ + 4 ∷ + 1 ∷ [])
  reconstruct = refl

  lower-obstruction : isYes (decode 2 ((-[1+ 0 ] ∷ + 0 ∷ []) ∷ [] , ((+ 5 ∷ []) ∷ [] , + 8 ∷ []))) ≡ false
  lower-obstruction = refl

  top-obstruction : isYes (decode 2 ((-[1+ 0 ] ∷ + 1 ∷ []) ∷ [] , ((+ 5 ∷ []) ∷ [] , + 9 ∷ []))) ≡ false
  top-obstruction = refl

module Three where
  open D 2

  solution : ∀ e {y} → Dec (Solution e y) → Maybe (Vec ℤ (N e))
  solution _ (yes (w , _)) = just w
  solution _ (no _) = nothing

  residues : ℤ → Res 2
  residues c = (-[1+ 5 ] ∷ -[1+ 5 ] ∷ -[1+ 5 ] ∷ []) ∷ (-[1+ 2 ] ∷ -[1+ 2 ] ∷ -[1+ 2 ] ∷ []) ∷ [] ,
               ((-[1+ 5 ] ∷ []) ∷ (-[1+ 2 ] ∷ []) ∷ [] , c ∷ [])

  reconstruct : solution 2 (decode 2 (residues (+ 45))) ≡ just (+ 1 ∷ + 2 ∷ + 3 ∷ + 4 ∷ + 5 ∷ + 6 ∷ + 7 ∷ + 8 ∷ + 9 ∷ [])
  reconstruct = refl

  obstruction : isYes (decode 2 (residues (+ 44))) ≡ false
  obstruction = refl
