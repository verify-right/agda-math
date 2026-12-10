{-# OPTIONS --safe --without-K #-}
-- Transitions n → n + 1 on ℕ: the trace 0, 1, 2, 3 is valid and the trace
-- 0, 2 is not.
module Graph.TraceExample where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes; from-no)

Step : ℕ → ℕ → Set
Step m n = suc m ≡ n

open import Graph.Trace Step

counting : Valid 0 (1 ∷ 2 ∷ 3 ∷ [])
counting = from-yes (valid? (λ m n → suc m ≟ n) 0 (1 ∷ 2 ∷ 3 ∷ []))

skipping : ¬ Valid 0 (2 ∷ [])
skipping = from-no (valid? (λ m n → suc m ≟ n) 0 (2 ∷ []))
