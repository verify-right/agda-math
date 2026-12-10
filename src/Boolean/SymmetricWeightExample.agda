{-# OPTIONS --safe --without-K #-}
-- x = 1101101 has weight 5 = 101₂. Then e₁(x) = 5, e₂(x) = 10, e₄(x) = 5,
-- whose parities 1, 0, 1 are the binary digits of 5.
module Boolean.SymmetricWeightExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Boolean.SymmetricWeight

x : List Bool
x = true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ []

values : esymm 1 (map bit x) ≡ 5 × esymm 2 (map bit x) ≡ 10 × esymm 4 (map bit x) ≡ 5
values = refl , refl , refl

digits : digit 0 (weight x) ≡ true × digit 1 (weight x) ≡ false × digit 2 (weight x) ≡ true
digits = refl , refl , refl
