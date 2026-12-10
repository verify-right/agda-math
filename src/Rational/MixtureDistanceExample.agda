{-# OPTIONS --safe --without-K #-}
-- History z ∈ {0, 1} with P = (1/2, 1/2); conditional laws p₀ = q₀ and
-- p₁ = (1, 0), q₁ = (0, 1). The joint L¹ distance is ½·0 + ½·2 = 1.
module Rational.MixtureDistanceExample where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Rational.MixtureDistance

P : Fin 2 → ℚ
P _ = ½

p q : Fin 2 → Fin 2 → ℚ
p zero _ = ½
p (suc _) zero = 1ℚ
p (suc _) (suc _) = 0ℚ
q zero _ = ½
q (suc _) zero = 0ℚ
q (suc _) (suc _) = 1ℚ

averaged : _ ≡ _
averaged = mixture P (λ _ → from-yes (0ℚ QP.≤? ½)) p q

