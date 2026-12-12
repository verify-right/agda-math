{-# OPTIONS --safe --without-K #-}
-- In RM(1, 2): p = 1 + x + y (x the outer variable) has table
-- (1, 0, 0, 1) over the points 00, 01, 10, 11, and degree 1.
module Codes.ReedMullerEvaluationExample where

open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.ReedMuller using (RM)
open import Codes.ReedMullerEvaluation

-- 1 + x + y = (1 + y) + x·1.
p : Poly 2
p = (true , true) , (true , false)

values : table p ≡ true ∷ false ∷ false ∷ true ∷ []
values = refl

degree-one : DegLt 2 p
degree-one = (tt , tt) , (tt , refl)

codeword : RM 1 2 (true ∷ false ∷ false ∷ true ∷ [])
codeword = complete 1 {2} p degree-one
