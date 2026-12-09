{-# OPTIONS --safe --without-K #-}
-- Baby-step giant-step in the additive group ℤ, by `refl`.
module DiscreteLog.BabyStepGiantStepExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-0-abelianGroup; _≟_)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import DiscreteLog.BabyStepGiantStep +-0-abelianGroup _≟_

-- 23·3 = 69 with N = 5 (N² = 25 > 23): j = 4, i = 3.
example : bsgs (+ 3) (+ 69) 5 ≡ just 23
example = refl

linear-example : linear (+ 3) (+ 69) 30 ≡ just 23
linear-example = refl
