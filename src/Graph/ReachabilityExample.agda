{-# OPTIONS --safe --without-K #-}
-- Edges 0 → 1 → 2 → 0 and an isolated vertex 3.
-- 2 is reachable from 0; 3 is not reachable from 0; every vertex reaches
-- itself. The decision returns a walk, whose vertex list is 0, 1, 2.
module Graph.ReachabilityExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Bool.Properties using (T?)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes; from-no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)

edge : Fin 4 → Fin 4 → Bool
edge 0F 1F = true
edge 1F 2F = true
edge 2F 0F = true
edge _ _ = false

E : Fin 4 → Fin 4 → Set
E i j = T (edge i j)

open import Graph.Reachability E (λ i j → T? (edge i j))

zero-to-two : Star E 0F 2F
zero-to-two = from-yes (reachable? 0F 2F)

not-three : ¬ Star E 0F 3F
not-three = from-no (reachable? 0F 3F)

route : vertices (proj₂ (proj₂ (from-yes (within? 4 0F 2F)))) ≡ 0F ∷ 1F ∷ 2F ∷ []
route = refl
