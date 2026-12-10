{-# OPTIONS --safe --without-K #-}
-- Counting reduced echelon matrices.
--
-- Over F₂ there are [4, 2]₂ = 35 matrices of shape 2 × 4 and rank 2; over F₃
-- there are [3, 1]₃ = 13 of shape 1 × 3, one for each point of the
-- projective plane over F₃. The code of a matrix and its decoding agree.
module LinearAlgebra.ReducedEchelon.CountExample where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import LinearAlgebra.ReducedEchelon.Count as Count
import LinearAlgebra.ReducedEchelon.Shape as Shape
import Data.Nat.Properties as ℕP
import Combinatorics.QBinomial

module F₂ = Count 2
module F₃ = Count 3

planes : Combinatorics.QBinomial.binom ℕP.+-*-commutativeSemiring 2 4 2 ≡ 35
planes = refl

points : Combinatorics.QBinomial.binom ℕP.+-*-commutativeSemiring 3 3 1 ≡ 13
points = refl

open Shape (Fin 2)

-- The 2 × 4 matrix [ 1 0 1 0 ; 1 1 0 1 ]: free (1, 1), free (0, 1), pivot, pivot.
E : RREF 4 2
E = free (suc zero ∷ suc zero ∷ []) (free (zero ∷ suc zero ∷ []) (pivot (pivot [])))

code-value : toℕ (F₂.code E) ≡ 32
code-value = refl

round-trip : F₂.decode 4 2 (F₂.code E) ≡ E
round-trip = refl
