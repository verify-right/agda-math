{-# OPTIONS --safe --without-K #-}

-- State (public counter, secret key).  Each step increments the counter
-- and adds the key to a secret accumulator; only the counter is
-- observed.  States with the same counter give the same traces,
-- whatever the secrets.
module Semantics.NoninterferenceExample where

open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Semantics.Noninterference

State = ℕ × ℕ × ℕ   -- counter, key, accumulator

M : System State ℕ
M = record { step = λ (c , k , a) → suc c , k , a + k ; obs = proj₁ }

_~_ : State → State → Set
x ~ y = proj₁ x ≡ proj₁ y

U : Unwinding M _~_
U = record { step-~ = cong suc ; obs-~ = λ p → p }

traces-agree : System.trace M 3 (0 , 5 , 0) ≡ System.trace M 3 (0 , 42 , 7)
traces-agree = Unwinding.unwinding U 3 {0 , 5 , 0} {0 , 42 , 7} refl
