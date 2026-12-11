{-# OPTIONS --safe --without-K #-}
-- ℤ/6, A = B = {0, 1, 2}: A + B = {0, …, 4}, r = (1, 2, 3, 2, 1, 0), E = 19.
-- (|A||B|)² = 81 ≤ 95 = |A + B|·E and E = 19 ≤ 27 = |A|²|B|.
module Counting.EnergySumsetExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Nat.Base using (_≤_; _*_)
open import Data.Vec.Base using (_∷_; []; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fourier.CyclicGroup 5 using (cyclic)
open import Counting.ProductInjection using (size)
open import Counting.RuzsaCovering cyclic using (sumset)
open import Counting.EnergySumset cyclic

A : Fin 6 → Bool
A 0F = true
A 1F = true
A 2F = true
A _ = false

counts : tabulate (representations A A) ≡ 1 ∷ 2 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []
counts = refl

values : energy A A ∷ size (sumset A A) ∷ [] ≡ 19 ∷ 5 ∷ []
values = refl

lower : (size A * size A) * (size A * size A) ≤ size (sumset A A) * energy A A
lower = energy-sumset A A
