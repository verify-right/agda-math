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

open import Algebra.UnitRoots ℤ4 using (UnitDiff)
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
