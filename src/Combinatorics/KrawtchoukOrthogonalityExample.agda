{-# OPTIONS --safe --without-K #-}
-- n = 3: Σ_x K₁(|x|)² = 2³·C(3,1) = 24 and Σ_x K₁(|x|)·K₂(|x|) = 0.
module Combinatorics.KrawtchoukOrthogonalityExample where

open import Data.Integer.Base using (+_; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (vectors; weight; zeros)
open import Probability.Krawtchouk using (Σ; K)

_ : Σ (λ x → K (weight x) (zeros x) 1 * K (weight x) (zeros x) 1) (vectors 3) ≡ + 24
_ = refl

_ : Σ (λ x → K (weight x) (zeros x) 1 * K (weight x) (zeros x) 2) (vectors 3) ≡ + 0
_ = refl
