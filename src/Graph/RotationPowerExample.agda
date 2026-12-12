{-# OPTIONS --safe --without-K #-}
-- The 4-cycle ℤ/4 with ports ±1 (true = +1): R(v, s) = (v ± 1, ∓1).
-- The walk 0 →+1→ 1 →+1→ 2 →−1→ 1 ends at 1 with arrivals (−1, −1, +1),
-- reported reversed: (+1, −1, −1). Walking back returns to (0, +1 +1 −1).
module Graph.RotationPowerExample where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Graph.RotationMap using (Involutive)
open import Graph.RotationPower

step : Fin 4 → Bool → Fin 4
step 0F true = 1F
step 1F true = 2F
step 2F true = 3F
step 3F true = 0F
step 0F false = 3F
step 1F false = 0F
step 2F false = 1F
step 3F false = 2F

R : Fin 4 × Bool → Fin 4 × Bool
R (v , s) = step v s , not s

R-involutive : Involutive R
R-involutive (0F , true) = refl
R-involutive (1F , true) = refl
R-involutive (2F , true) = refl
R-involutive (3F , true) = refl
R-involutive (0F , false) = refl
R-involutive (1F , false) = refl
R-involutive (2F , false) = refl
R-involutive (3F , false) = refl

forward : power R (0F , true ∷ true ∷ false ∷ []) ≡ (1F , true ∷ false ∷ false ∷ [])
forward = refl

back : power R (1F , true ∷ false ∷ false ∷ []) ≡ (0F , true ∷ true ∷ false ∷ [])
back = refl

by-theorem = power-involutive R R-involutive (0F , true ∷ true ∷ false ∷ [])
