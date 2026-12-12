{-# OPTIONS --safe --without-K #-}
-- Metropolis chain on {0, 1} targeting π = (1/3, 2/3) from the uniform
-- proposal Q = ½: a(x, y) = min(1, π(y)/π(x)), so a(0,1) = 1, a(1,0) = ½,
-- and K = ((½, ½), (¼, ¾)). Both πK = π and its derivation from
-- detailed balance are checked.
module Rational.AcceptRejectExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Rational.Base using (ℚ; 1ℚ; ½; _*_; _/_)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (Matrix; Weights; _>>=_; total)
open import Rational.AcceptReject

Q a : Matrix 2 2
Q _ _ = ½
a 1F 0F = ½
a _ _ = 1ℚ

π : Weights 2
π 0F = + 1 / 3
π 1F = + 2 / 3

invariant : ∀ y → (π >>= K Q a) y ≡ π y
invariant 0F = refl
invariant 1F = refl

balance : ∀ x y → π x * (Q x y * a x y) ≡ π y * (Q y x * a y x)
balance 0F 0F = refl
balance 0F 1F = refl
balance 1F 0F = refl
balance 1F 1F = refl

rows : ∀ x → total (Q x) ≡ 1ℚ
rows 0F = refl
rows 1F = refl

by-theorem : ∀ y → (π >>= K Q a) y ≡ π y
by-theorem = stationary Q a π rows balance
