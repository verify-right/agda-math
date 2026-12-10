{-# OPTIONS --safe --without-K #-}
-- {0, 10, 110, 111} is a complete prefix code: with L = 3,
-- 2² + 2¹ + 2⁰ + 2⁰ = 8 = 2³, so Kraft's inequality is an equality.
module Codes.KraftExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Nat.Base using (_≤_; z≤n; s≤s; _^_; _∸_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.Kraft

code : List Word
code = (false ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ []

prefix-code : PrefixCode code
prefix-code =
    (((λ { (_ , ()) }) , (λ { (_ , ()) })) ∷ ((λ { (_ , ()) }) , (λ { (_ , ()) })) ∷ ((λ { (_ , ()) }) , (λ { (_ , ()) })) ∷ [])
  ∷ (((λ { (_ , ()) }) , (λ { (_ , ()) })) ∷ ((λ { (_ , ()) }) , (λ { (_ , ()) })) ∷ [])
  ∷ (((λ { (_ , ()) }) , (λ { (_ , ()) })) ∷ [])
  ∷ [] ∷ []

short : All (λ c → length c ≤ 3) code
short = s≤s z≤n ∷ s≤s (s≤s z≤n) ∷ s≤s (s≤s (s≤s z≤n)) ∷ s≤s (s≤s (s≤s z≤n)) ∷ []

bound : Σ code (λ c → 2 ^ (3 ∸ length c)) ≤ 2 ^ 3
bound = kraft 3 code prefix-code short

tight : Σ code (λ c → 2 ^ (3 ∸ length c)) ≡ 2 ^ 3
tight = refl
