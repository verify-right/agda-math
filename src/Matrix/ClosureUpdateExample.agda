{-# OPTIONS --safe --without-K #-}
-- Distances on the directed path 0 → 1 → 2 with weights 5 and 4, over ℕ with ∞
-- under (min, +). Vertex 0 is not reachable from 2. A new edge 2 → 0 of weight 1
-- gives d(2, 1) = 1 + 5 = 6, computed from the old distances alone.
module Matrix.ClosureUpdateExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (⊓-zeroʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Binary.Construct.Add.Point.Equality {A = ℕ} _≡_ using ([_]; ≈∙-refl)
open import Relation.Nullary.Construct.Add.Point using (∙; [_])
open import Algebra.MinPlus using (minPlus)
open import Matrix.EnrichedCategory minPlus using (Bounded; Matrix; _≋_; _⊞_)

-- 0 is the least distance, the greatest element of the order.
bounded : Bounded
bounded [ x ] = [ ⊓-zeroʳ x ]
bounded ∙ = ≈∙-refl refl

open import Matrix.Closure minPlus bounded using (closure)
open import Matrix.ClosureUpdate minPlus bounded using (add; edge; closure-edge)

path : Matrix 3 3
path 0F 1F = [ 5 ]
path 1F 2F = [ 4 ]
path _ _ = ∙

before : closure path 0F 2F ≡ [ 9 ]
before = refl

unreachable : closure path 2F 1F ≡ ∙
unreachable = refl

after : add 2F 0F [ 1 ] (closure path) 2F 1F ≡ [ 6 ]
after = refl

agrees : closure (path ⊞ edge 2F 0F [ 1 ]) ≋ add 2F 0F [ 1 ] (closure path)
agrees = closure-edge 2F 0F [ 1 ] path
