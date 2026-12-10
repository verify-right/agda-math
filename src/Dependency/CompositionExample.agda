{-# OPTIONS --safe --without-K #-}
-- Inputs x₀, x₁, x₂. Intermediate values g₀ = x₀ + x₁ (depends on {0, 1})
-- and g₁ = x₂ (depends on {2}). The output f(g) = g₀ uses only g₀, so
-- f ∘ g depends on {0, 1} (`output`). The dependency matrices compose
-- by Boolean product (`matrix`).
module Dependency.CompositionExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Fin.Subset using (Subset; inside; outside; _∪_)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (_∷_; []; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Dependency.Composition

D : Fin 2 → Subset 3
D 0F = inside ∷ inside ∷ outside ∷ []
D 1F = outside ∷ outside ∷ inside ∷ []

g : Fin 2 → (Fin 3 → ℕ) → ℕ
g 0F x = x 0F + x 1F
g 1F x = x 2F

g-deps : ∀ j → Depends (D j) (g j)
g-deps 0F x y a = cong₂ _+_ (a 0F here) (a 1F (there here))
g-deps 1F x y a = a 2F (there (there here))

J : Subset 2
J = inside ∷ outside ∷ []

f : (Fin 2 → ℕ) → ℕ
f y = y 0F

f-deps : Depends J f
f-deps y y′ a = a 0F here

output : Depends (⋃[ J ] D) (λ x → f (λ j → g j x))
output = compose f g f-deps g-deps

union-value : ⋃[ J ] D ≡ inside ∷ inside ∷ outside ∷ []
union-value = refl

matrix : ((λ (_ : Fin 1) → J) ⊙ D) 0F ≡ inside ∷ inside ∷ outside ∷ []
matrix = refl

-- The pair (g₀, g₁) depends on {0, 1} ∪ {2}.
both : Depends (D 0F ∪ D 1F) (λ x → g 0F x , g 1F x)
both = pair (g 0F) (g 1F) (g-deps 0F) (g-deps 1F)
