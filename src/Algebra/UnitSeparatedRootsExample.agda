{-# OPTIONS --safe --without-K #-}
-- Schwartz–Zippel over ℤ/4 on the unit-separated grid {0, 1}².
-- f(x, y) = 2xy is nonzero and ≡ 0 mod 2. It vanishes at 3 of the 4 grid
-- points; the bound reads 2·3 ≤ 2·1·2² (`zero-count`, `bound`).
module Algebra.UnitSeparatedRootsExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n; _*_; _^_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Ring.FiniteTable

ℤ4 : CommutativeRing _ _
ℤ4 = ring (modular 3) (from-yes (laws? (modular 3)))

open import Algebra.UnitRoots ℤ4 using (UnitDiff; roots-bound)
open import Algebra.UnitSeparatedRoots ℤ4 _≟_

S : List (Fin 4)
S = 0F ∷ 1F ∷ []

separated : AllPairs UnitDiff S
separated = ((1F , refl) ∷ []) ∷ [] ∷ []

f : MPoly 2 1
f = poly (poly (const 0F ∷ const 0F ∷ []) ∷ poly (const 0F ∷ const 2F ∷ []) ∷ [])

nonzero : IsZero f → ⊥
nonzero (_ , (_ , () , _) , _)

zero-count : zeros (evalM f) (grid S 2) ≡ 3
zero-count = refl

bound : length S * zeros (evalM f) (grid S 2) ≤ 2 * 1 * length S ^ 2
bound = schwartz-zippel 2 f nonzero S separated

-- Total degree: g(x, y) = x + y has individual degrees 1 but total degree 1,
-- so the bound is 2·1 ≤ 1·2² instead of 2·1 ≤ 2·1·2²... (here zeros = 1).
open import Algebra.SchwartzZippel.TotalDegree ℤ4 _≟_ UnitDiff roots-bound using (TD; total-degree)
open import Data.Nat.Base using (suc; zero)

g : MPoly 2 1
g = poly (poly (const 0F ∷ const 1F ∷ []) ∷ poly (const 1F ∷ const 0F ∷ []) ∷ [])

td-g : TD g 1
td-g 0F = (λ _ → td-c0) , λ ()
  where
  td-c0 : TD (poly (const 0F ∷ const 1F ∷ [])) 1
  td-c0 0F = (λ _ → _) , λ ()
  td-c0 1F = (λ _ → _) , λ { (s≤s ()) }
td-g 1F = (λ _ → td-c1) , λ { (s≤s ()) }
  where
  td-c1 : TD (poly (const 1F ∷ const 0F ∷ [])) 0
  td-c1 0F = (λ _ → _) , λ ()
  td-c1 1F = (λ ()) , λ _ → refl

nonzero-g : IsZero g → ⊥
nonzero-g (_ , (() , _) , _)

total-bound : length S * zeros (evalM g) (grid S 2) ≤ 1 * length S ^ 2
total-bound = total-degree 2 g 1 td-g nonzero-g S separated
