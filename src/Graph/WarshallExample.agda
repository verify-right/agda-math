{-# OPTIONS --safe --without-K #-}
-- Edges 0 → 1 → 2 on Fin 3. W 1 (only vertex 0 as intermediate) does not
-- connect 0 to 2; W 2 (vertices 0, 1) does (`before`, `after`), and the
-- chain 0 → 1 → 2 is recovered from the table (`route`).
module Graph.WarshallExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.List.Base using ([]; _∷_)
open import Data.Sum.Base using (inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

R : Fin 3 → Fin 3 → Bool
R 0F 1F = true
R 1F 2F = true
R _ _ = false

open import Graph.Warshall R

before : W 1 0F 2F ≡ false
before = refl

after : W 2 0F 2F ≡ true
after = refl

route : Chain 0F (1F ∷ []) 2F
route = step _ (edge _)

reach : T (W 3 0F 2F)
reach = closure-complete 0F 2F (inj₂ (1F ∷ [] , route))

