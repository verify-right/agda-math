{-# OPTIONS --safe --without-K #-}
-- n = 4, h = 2: translation by 2 splits ℤ/4 into d = 2 cycles {0, 2},
-- {1, 3} of length m = 2. With T(a, b) = 0 if a = b = 1 and 1 otherwise,
-- weight x = 1 when no edge i → i + 2 joins two ones. Each cycle has 3
-- such labellings, so there are 3² = 9 (`count`, computed directly, and
-- `enumerator`).
module Matrix.CompositeCycleExample where

open import Data.Nat.Base using (ℕ; _^_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

T : Fin 2 → Fin 2 → ℕ
T 1F 1F = 0
T _ _ = 1

open import Matrix.CompositeCycle ℕP.+-*-commutativeSemiring 2 T 4 2
import Data.List.Base as List
import Matrix.Transfer ℕP.+-*-commutativeSemiring (List.allFin 2) as Tr
open import Counting.Finite using (vectors)
open import Counting.WeightedFinite ℕP.+-0-commutativeMonoid using (Σ[_])

count : Σ[ vectors 2 4 ] weight ≡ 9
count = refl

cycle-count : Σ[ vectors 2 2 ] cyc ≡ 3
cycle-count = refl

factorized : Σ[ vectors 2 4 ] weight ≡ 3 ^ 2
factorized = enumerator

-- The cycle sum is the trace of the transfer matrix [[1, 1], [1, 0]]²: 2 + 1 = 3.
trace-form : Σ[ vectors 2 4 ] weight ≡ (Tr.Σ (λ a → Tr.power T 1 a a)) ^ 2
trace-form = enumerator-trace 1 refl
