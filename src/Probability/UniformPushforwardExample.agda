{-# OPTIONS --safe --without-K #-}
-- x ↦ x mod 3 on Fin 6 has fibres of size 2, so it pushes the uniform law
-- to the uniform law on Fin 3 (weights 1/3). Uses agda-probability
-- `Probability.FibrePushforward` (migrated from agda-math).
module Probability.UniformPushforwardExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_)
open import Data.Vec.Base using (_∷_; []; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (weights; pushforward; uniform; count)
open import Probability.FibrePushforward

mod3 : Fin 6 → Fin 3
mod3 0F = 0F
mod3 1F = 1F
mod3 2F = 2F
mod3 3F = 0F
mod3 4F = 1F
mod3 5F = 2F

laws : tabulate (weights (pushforward mod3 (uniform 5))) ≡ + 1 / 3 ∷ + 1 / 3 ∷ + 1 / 3 ∷ []
laws = refl

two = constant-fibres mod3 2 (λ { 0F → refl ; 1F → refl ; 2F → refl })
