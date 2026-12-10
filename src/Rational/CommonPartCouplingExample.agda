{-# OPTIONS --safe --without-K #-}
-- p = (1/2, 1/2), q = (1/4, 3/4): a = (1/4, 1/2) and d = 1/4 = ½(1/4 + 1/4).
-- The coupling C = [[1/4, 1/4], [0, 1/2]] has marginals p, q and
-- off-diagonal mass 1/4.
module Rational.CommonPartCouplingExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; ½)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.CommonPartCoupling

p q : Fin 2 → ℚ
p _ = ½
q zero = + 1 / 4
q (suc _) = + 3 / 4

d-value : d p q refl refl ≡ + 1 / 4
d-value = refl

open Coupling p q refl refl

entry : C zero (suc zero) ≡ + 1 / 4
entry = refl

off-diagonal : _ ≡ + 1 / 4
off-diagonal = mismatch
