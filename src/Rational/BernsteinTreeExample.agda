{-# OPTIONS --safe --without-K #-}
-- P(r) = r − r² on [0, 1], target bound M = 1/4 (the true maximum).
-- One leaf has coefficients (0, 1/2, 0), so it proves only P ≤ 1/2 and is
-- rejected; splitting at 1/2 gives (0, 1/4, 1/4) and (1/4, 1/4, 0).
module Rational.BernsteinTreeExample where

open import Data.Bool.Base using (false)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _≤_)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Relation.Nullary.Decidable using (toWitness; isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.Bernstein using (module Generator)
open Generator using (coefficients)

P : Vec ℚ 3
P = 0ℚ ∷ 1ℚ ∷ -[1+ 0 ] / 1 ∷ []

quarter half : ℚ
quarter = + 1 / 4
half = + 1 / 2

open import Rational.BernsteinTree P quarter
import Algebra.Bundles
import Data.Rational.Properties as ℚP
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) as V

one-leaf : Tree 0ℚ 1ℚ
one-leaf = leaf (coefficients 2 0ℚ 1ℚ P)

rejected : isYes (valid? one-leaf) ≡ false
rejected = refl

two-leaves : Tree 0ℚ 1ℚ
two-leaves = split half (leaf (coefficients 2 0ℚ half P)) (leaf (coefficients 2 half 1ℚ P))

leaves : coefficients 2 0ℚ half P ∷ coefficients 2 half 1ℚ P ∷ []
       ≡ (0ℚ ∷ quarter ∷ quarter ∷ []) ∷ (quarter ∷ quarter ∷ 0ℚ ∷ []) ∷ []
leaves = refl

bound : ∀ r → 0ℚ ≤ r → r ≤ 1ℚ → V.eval P r ≤ quarter
bound = sound two-leaves (toWitness {a? = valid? two-leaves} _)

-- Interval coefficients: every c ≤ (0, 1, −1) coefficientwise, here
-- c = (−1/2, 1, −1), satisfies P_c ≤ 1/4 on [0, 1].
open import Rational.IntervalCoefficients using (bounded-above)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using ([]; _∷_)

c : Vec ℚ 3
c = -[1+ 0 ] / 2 ∷ 1ℚ ∷ -[1+ 0 ] / 1 ∷ []

box-bound : ∀ r → 0ℚ ≤ r → r ≤ 1ℚ → V.eval c r ≤ quarter
box-bound = bounded-above {c = c} {high = P} {lo = 0ℚ} {hi = 1ℚ} ℚP.≤-refl
  (toWitness {a? = -[1+ 0 ] / 2 ℚP.≤? 0ℚ} _ ∷ ℚP.≤-refl ∷ ℚP.≤-refl ∷ []) bound
