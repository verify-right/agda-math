{-# OPTIONS --safe --without-K #-}
-- p = 2 over ℤ: P₂(x, y) = xy, so (1, 0) ⊕ (1, 0) = (2, −1), and its ghost
-- component 2² + 2·(−1) = 2 is the sum of the ghost components 1 + 1.
module Algebra.WittTwoExample where

open import Data.Integer.Base using (+_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Product.Base using (proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.WittTwo +-*-commutativeRing {1} (from-yes (prime? 2))

_ : ⟨ + 1 , + 0 ⟩ ⊕ ⟨ + 1 , + 0 ⟩ ≡ ⟨ + 2 , -[1+ 0 ] ⟩
_ = refl

_ : proj₂ (ghost (⟨ + 1 , + 0 ⟩ ⊕ ⟨ + 1 , + 0 ⟩)) ≡ + 2
_ = refl
