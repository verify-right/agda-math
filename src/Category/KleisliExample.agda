{-# OPTIONS --safe --without-K #-}

-- Partial functions compose in the Kleisli category of Maybe:
-- predecessor ≫ predecessor sends 5 to 3 and 1 to nothing.
module Category.KleisliExample where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Category.Kleisli using (Monad; maybe)
open Monad (maybe {0ℓ}) using (_>=>_)

pred? : ℕ → Maybe ℕ
pred? zero = nothing
pred? (suc n) = just n

twice-five : (pred? >=> pred?) 5 ≡ just 3
twice-five = refl

twice-one : (pred? >=> pred?) 1 ≡ nothing
twice-one = refl
