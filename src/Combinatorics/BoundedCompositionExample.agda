{-# OPTIONS --safe --without-K #-}
module Combinatorics.BoundedCompositionExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Combinatorics.BoundedComposition

-- Words of length 3 over {0,1,2,3} with digit sum 3: ten of them.
ten : C 4 3 3 ≡ 10
ten = refl

-- The word (1, 0, 2) has a rank, and unranking returns it.
word : Layer 4 3 3
word = (suc zero ∷ zero ∷ suc (suc zero) ∷ []) , refl

round-trip : unrank (rank word) ≡ word
round-trip = refl

-- C(4, 64, 133) through the tabulated recurrence (sums up to 133).
module T = Table 4 133

large : T.fast 64 (fromℕ 133) ≡ 2431602111493789746437827710854208
large = refl

-- The table agrees with the recurrence; stating the instance through
-- `row-correct` avoids unfolding the exponential recursion C 4 64 133.
large-C : C 4 64 (toℕ (fromℕ 133)) ≡ 2431602111493789746437827710854208
large-C = trans (sym (T.row-correct 64 (fromℕ 133))) large

-- Symmetry: C(4, 5, 4) = C(4, 5, 15 − 4) = 65.
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans)
open import Relation.Nullary.Decidable using (from-yes)
import Data.Nat.Properties as ℕP

symmetric-value : C 4 5 4 ≡ 65
symmetric-value = refl

mirrored : C 4 5 4 ≡ C 4 5 11
mirrored = Complement.symmetric 3 5 4 (from-yes (4 ℕP.≤? 15))
