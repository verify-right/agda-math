{-# OPTIONS --safe --without-K #-}

-- The least k < 20 with 50 ≤ k² is 8 (7² = 49).
module Search.LeastWitnessExample where

open import Data.Nat.Base using (ℕ; _*_; _≤_)
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Search.LeastWitness

witness : ∀ {A : ℕ → Set} {B : Set} → (Data.Product.Base.Σ ℕ A) ⊎ B → Maybe ℕ
witness (inj₁ (k , _)) = just k
witness (inj₂ _)       = nothing

eight : witness (search (λ k → 50 ≤? k * k) 20) ≡ just 8
eight = refl
