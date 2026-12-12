{-# OPTIONS --safe --without-K #-}
-- a = (1, 2): the signed sums ±1 ± 2 are 3, −1, 1, −3, with fourth powers
-- summing to 164 = 2²·(3·5² − 2·17).
module Combinatorics.RademacherMomentsExample where

open import Data.Integer.Base using (+_)
import Data.Integer.Base
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.RademacherMoments +-*-commutativeRing using (signs; quad; two^; fourth-value)

_ : signs (+ 1 ∷ + 2 ∷ []) (+ 0) quad ≡ + 164
_ = refl

_ : two^ (+ 1 ∷ + 2 ∷ []) Data.Integer.Base.* fourth-value (+ 1 ∷ + 2 ∷ []) (+ 0) ≡ + 164
_ = refl
  where import Data.Integer.Base
