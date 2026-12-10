{-# OPTIONS --safe --without-K #-}
-- Sum-check over ℤ for the table w(b₁, b₂) = 1 + 2b₁ + 3b₂ + 4b₁b₂,
-- whose cube sum is 1 + 3 + 4 + 10 = 18, with challenges (5, 7).
module Multilinear.SumcheckExample where

open import Data.Bool.Base using (true; false)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.Multilinear +-*-commutativeRing using (Table; mle)
open import Bits.Walsh +-*-commutativeRing using (Σ)
open import Multilinear.Sumcheck +-*-commutativeRing

w : Table 2
w (false ∷ false ∷ []) = + 1
w (true ∷ false ∷ []) = + 3
w (false ∷ true ∷ []) = + 4
w (true ∷ true ∷ []) = + 10

challenges : Vec ℤ 2
challenges = + 5 ∷ + 7 ∷ []

-- Round 1: halves sum to 5 and 13; at r₁ = 5 the line gives 45.
-- Round 2: the folded table is (11, 34); at r₂ = 7 the line gives 172.
transcript : prove w challenges ≡ (+ 5 , + 13) ∷ (+ 11 , + 34) ∷ []
transcript = refl

final : mle w challenges ≡ + 172
final = refl

accepted : Accept (Σ w) (mle w) challenges (prove w challenges)
accepted = completeness w challenges
