{-# OPTIONS --safe --without-K #-}
-- ℤ/6, A = {0, 1, 2, 3}, B = {0, 3}: the scan keeps T = {0, 1, 2}
-- (3 + B = 0 + B), |T|·|B| = 6 ≤ 6 = |A + B|, and 3 = 0 + 3 − 0.
module Counting.RuzsaCoveringExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F)
open import Data.Nat.Base using (_≤_; _*_)
open import Data.Product.Base using (proj₁)
open import Data.Vec.Base using (Vec; _∷_; []; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fourier.CyclicGroup 5 using (cyclic)
open import Counting.ProductInjection using (size)
open import Counting.RuzsaCovering cyclic

A B : Fin 6 → Bool
A 0F = true
A 1F = true
A 2F = true
A 3F = true
A _ = false
B 0F = true
B 3F = true
B _ = false

T : Fin 6 → Bool
T = representatives A B 0F refl

kept : tabulate T ≡ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []
kept = refl

sizes : size T ∷ size B ∷ size (sumset A B) ∷ [] ≡ 3 ∷ 2 ∷ 6 ∷ []
sizes = refl

bound : size T * size B ≤ size (sumset A B)
bound = covering-size A B 0F refl

-- The computed witness for a = 3 is t = 0.
witness : proj₁ (covering A B 0F refl 3F refl) ≡ 0F
witness = refl
