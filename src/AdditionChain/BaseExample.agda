{-# OPTIONS --safe --without-K #-}
-- 13 = 1101₂: the binary method reads bits 1, 0, 1 after the leading 1,
-- giving the chain 1, 2, 3, 6, 12, 13 (5 steps ≤ 2 · 3). Run in the
-- multiplicative monoid of ℕ on x = 2 it computes 2¹³ = 8192.
module AdditionChain.BaseExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (*-1-monoid)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Vec.Base using ([]; _∷_; lookup)
open import Data.Fin.Base using (zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import AdditionChain.Base
open Exponentiation *-1-monoid using (eval)

thirteen = binary (true ∷ false ∷ true ∷ [])

chain : values (proj₂ thirteen) ≡ 13 ∷ 12 ∷ 6 ∷ 3 ∷ 2 ∷ 1 ∷ []
chain = refl

steps : proj₁ thirteen ≡ 5
steps = refl

power : lookup (eval (proj₂ thirteen) 2) zero ≡ 8192
power = refl
