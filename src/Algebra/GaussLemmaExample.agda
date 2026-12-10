{-# OPTIONS --safe --without-K #-}
-- In ℤ/9, P = (3) = {0, 3, 6} is a prime ideal (although ℤ/9 has zero
-- divisors). f = 3 + 2X and g = 6 + 3X + X² have first coefficients
-- outside P at a = 1 and b = 2; fg = 3X + 2X³ in ℤ/9, and its
-- coefficient 2 at a + b = 3 lies outside P.
module Algebra.GaussLemmaExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _%_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 6F)
open import Data.Fin.Properties using (all?)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; from-yes; _→?_; _⊎?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

ℤ/9 : CommutativeRing _ _
ℤ/9 = ring (modular 8) (from-yes (laws? (modular 8)))

open CommutativeRing ℤ/9 using (_+_; _*_; -_)
open import Algebra.GaussLemma ℤ/9

-- x ∈ (3).
Three : Fin 9 → Set
Three x = toℕ x % 3 ≡ 0

three? : ∀ x → Dec (Three x)
three? x = toℕ x % 3 ≟ 0

ideal : PrimeIdeal _
ideal = record
  { _∈P = Three
  ; ∈-cong = λ { refl h → h }
  ; zero∈ = refl
  ; +∈ = λ {x} {y} → from-yes (all? λ x → all? λ y → three? x →? three? y →? three? (x + y)) x y
  ; -∈ = λ {x} → from-yes (all? λ x → three? x →? three? (- x)) x
  ; *∈ = λ x {y} → from-yes (all? λ x → all? λ y → three? y →? three? (x * y)) x y
  ; prime = λ {x} {y} → from-yes (all? λ x → all? λ y → three? (x * y) →? (three? x ⊎? three? y)) x y }

f g : ℕ → Fin 9
f 0 = 3F
f 1 = 2F
f _ = 0F
g 0 = 6F
g 1 = 3F
g 2 = 1F
g _ = 0F

coefficients : convolution f g 0 ≡ 0F × convolution f g 1 ≡ 3F × convolution f g 2 ≡ 0F × convolution f g 3 ≡ 2F
coefficients = refl , refl , refl , refl

outside : ¬ Three (convolution f g 3)
outside = gauss-lemma ideal f g 1 2
  (λ { 0 _ → refl ; (suc _) (ℕ.s≤s ()) })
  (λ ())
  (λ { 0 _ → refl ; 1 _ → refl ; (suc (suc _)) (ℕ.s≤s (ℕ.s≤s ())) })
  (λ ())
