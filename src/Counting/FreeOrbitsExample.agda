{-# OPTIONS --safe --without-K #-}
-- ℤ/2 acts on {0, 1, 2, 3} by swapping 0 ↔ 1 and 2 ↔ 3 (freely); the map
-- x ↦ ⌊x/2⌋ is constant on orbits, so its image has at most 4/2 points.
module Counting.FreeOrbitsExample where

open import Data.Nat.Base using (_≤_; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.FreeOrbits

act : Fin 2 → Fin 4 → Fin 4
act 0F x = x
act 1F 0F = 1F
act 1F 1F = 0F
act 1F 2F = 3F
act 1F 3F = 2F

free : ∀ x {g g′} → act g x ≡ act g′ x → g ≡ g′
free 0F {0F} {0F} _ = refl
free 0F {1F} {1F} _ = refl
free 1F {0F} {0F} _ = refl
free 1F {1F} {1F} _ = refl
free 2F {0F} {0F} _ = refl
free 2F {1F} {1F} _ = refl
free 3F {0F} {0F} _ = refl
free 3F {1F} {1F} _ = refl
free 0F {0F} {1F} ()
free 0F {1F} {0F} ()
free 1F {0F} {1F} ()
free 1F {1F} {0F} ()
free 2F {0F} {1F} ()
free 2F {1F} {0F} ()
free 3F {0F} {1F} ()
free 3F {1F} {0F} ()

half : Fin 4 → Fin 2
half 0F = 0F
half 1F = 0F
half 2F = 1F
half 3F = 1F

constant : ∀ g x → half (act g x) ≡ half x
constant 0F x = refl
constant 1F 0F = refl
constant 1F 1F = refl
constant 1F 2F = refl
constant 1F 3F = refl

bound : _ ≤ 4
bound = image-bound act free half constant
