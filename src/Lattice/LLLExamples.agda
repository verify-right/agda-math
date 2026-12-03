{-# OPTIONS --safe --without-K #-}
-- LLL reduction computed by refl. Expected bases come from a Python
-- mirror of `lll` using exact fractions; both examples agree with the
-- worked examples of the Wikipedia article "Lenstra–Lenstra–Lovász
-- lattice basis reduction algorithm".
module Lattice.LLLExamples where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_,′_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.LLL

done? : ∀ {k n} {B : Fin k → Fin n → ℤ} → Status B → Bool
done? (reduced _) = true
done? out-of-fuel = false

-- [[1, 1, 1], [-1, 0, 2], [3, 5, 6]] ↦ [[0, 1, 0], [1, 0, 1], [-1, 0, 2]] in 6 steps.
B₃ : Fin 3 → Fin 3 → ℤ
B₃ zero zero = + 1
B₃ zero (suc zero) = + 1
B₃ zero (suc (suc zero)) = + 1
B₃ (suc zero) zero = -[1+ 0 ]
B₃ (suc zero) (suc zero) = + 0
B₃ (suc zero) (suc (suc zero)) = + 2
B₃ (suc (suc zero)) zero = + 3
B₃ (suc (suc zero)) (suc zero) = + 5
B₃ (suc (suc zero)) (suc (suc zero)) = + 6

R₃ = lll 6 B₃

row₃ : ∀ {k} → (Fin k → Fin 3 → ℤ) → Fin k → _
row₃ C i = (C i zero ,′ C i (suc zero) ,′ C i (suc (suc zero)))

R₃-basis : (row₃ (basis R₃) zero ,′ row₃ (basis R₃) (suc zero) ,′ row₃ (basis R₃) (suc (suc zero)))
  ≡ ((+ 0 ,′ + 1 ,′ + 0) ,′ (+ 1 ,′ + 0 ,′ + 1) ,′ (-[1+ 0 ] ,′ + 0 ,′ + 2))
R₃-basis = refl

R₃-reduced : done? (status R₃) ≡ true
R₃-reduced = refl

-- Five steps are not enough.
R₃-short : done? (status (lll 5 B₃)) ≡ false
R₃-short = refl

-- [[201, 37], [1648, 297]] ↦ [[1, 32], [40, 1]] in 4 steps.
B₂ : Fin 2 → Fin 2 → ℤ
B₂ zero zero = + 201
B₂ zero (suc zero) = + 37
B₂ (suc zero) zero = + 1648
B₂ (suc zero) (suc zero) = + 297

R₂ = lll 4 B₂

R₂-basis : (basis R₂ zero zero ,′ basis R₂ zero (suc zero) ,′ basis R₂ (suc zero) zero ,′ basis R₂ (suc zero) (suc zero))
  ≡ (+ 1 ,′ + 32 ,′ + 40 ,′ + 1)
R₂-basis = refl

R₂-reduced : done? (status R₂) ≡ true
R₂-reduced = refl
