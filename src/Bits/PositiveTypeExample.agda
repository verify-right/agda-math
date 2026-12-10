{-# OPTIONS --safe --without-K #-}
-- On 𝔽₂², f = (2, 1, 1, 0) (at 00, 01, 10, 11) has Walsh spectrum
-- (4, 2, 2, 0) ≥ 0, so it is of positive type. For c = (1, −2, 0, 3):
-- W c = (2, 0, −4, 6), Σ_u W f(u)·(W c(u))² = 16 + 0 + 32 + 0 = 48, and
-- Q_f(c) = 12 = 48/4.
module Bits.PositiveTypeExample where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
import Data.Integer.Base
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Bits.Walsh QP.+-*-commutativeRing
open import Bits.PositiveType QP.+-*-commutativeRing
open Ordered ordered square-nonneg

int : Data.Integer.Base.ℤ → ℚ
int z = z ℚ./ 1
  where open import Data.Rational.Base using (_/_)

f c : Bits 2 → ℚ
f (false ∷ false ∷ []) = int (+ 2)
f (false ∷ true ∷ []) = int (+ 1)
f (true ∷ false ∷ []) = int (+ 1)
f (true ∷ true ∷ []) = int (+ 0)
c (false ∷ false ∷ []) = int (+ 1)
c (false ∷ true ∷ []) = int -[1+ 1 ]
c (true ∷ false ∷ []) = int (+ 0)
c (true ∷ true ∷ []) = int (+ 3)

spectrum : ∀ u → 0ℚ ≤ W f u
spectrum (false ∷ false ∷ []) = from-yes (0ℚ QP.≤? W f (false ∷ false ∷ []))
spectrum (false ∷ true ∷ []) = from-yes (0ℚ QP.≤? W f (false ∷ true ∷ []))
spectrum (true ∷ false ∷ []) = from-yes (0ℚ QP.≤? W f (true ∷ false ∷ []))
spectrum (true ∷ true ∷ []) = from-yes (0ℚ QP.≤? W f (true ∷ true ∷ []))

value : quadratic f c ≡ int (+ 12)
value = refl

nonneg : 0ℚ ≤ pow2 2 ℚ.* quadratic f c
nonneg = positive-type f spectrum c
