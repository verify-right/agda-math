{-# OPTIONS --safe --without-K #-}
-- The 4-cycle with ports 0 (forward) and 1 (back): A²(0, 0) = 2 and
-- A²(0, 2) = 2 (0→1→2 and 0→3→2), A²(0, 1) = 0 (parity).
module Graph.RotationWalkCountExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

cycle : Fin 4 × Fin 2 → Fin 4 × Fin 2
cycle (0F , 0F) = 1F , 1F
cycle (1F , 0F) = 2F , 1F
cycle (2F , 0F) = 3F , 1F
cycle (3F , 0F) = 0F , 1F
cycle (0F , 1F) = 3F , 0F
cycle (1F , 1F) = 0F , 0F
cycle (2F , 1F) = 1F , 0F
cycle (3F , 1F) = 2F , 0F

open import Graph.RotationWalkCount cycle

return : adjacency-power 2 0F 0F ≡ 2
return = refl

opposite : walks 2 0F 2F ≡ 2
opposite = refl

parity : adjacency-power 2 0F 1F ≡ 0
parity = refl
