{-# OPTIONS --safe --without-K #-}
-- Words x ∈ {0,1}² with x₀ = 0 are parametrized by u ↦ (0, u). Counting
-- those with x₁ = 1 gives the count of u = 1, namely 1 (`count-one`).
module Counting.ParametrizedExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Fin.Properties using () renaming (_≟_ to _≟F_)
open import Data.Vec.Base using (Vec; []; _∷_; head; tail)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Finite using (vectors; count)
open import Counting.Parametrized

φ : Vec (Fin 2) 1 → Vec (Fin 2) 2
φ u = 0F ∷ u

ψ : Vec (Fin 2) 2 → Vec (Fin 2) 1
ψ x = tail x

S : Vec (Fin 2) 2 → Set
S x = head x ≡ 0F

open import Relation.Nullary using (Dec)
import Relation.Nullary.Decidable
S? : ∀ x → Dec (S x)
S? x = head x ≟F 0F

count-one : count (vectors 2 2) (λ x → S? x Relation.Nullary.Decidable.×? (head (tail x) ≟F 1F))
          ≡ count (vectors 2 1) (λ u → head (tail (φ u)) ≟F 1F)
count-one = parametrized (vectors 2 2) (vectors 2 1) (≡-dec _≟F_) S? φ ψ (λ u → refl) (λ u → refl)
  (λ { (.0F ∷ x) refl → refl })
  (λ x → head (tail x) ≟F 1F)

