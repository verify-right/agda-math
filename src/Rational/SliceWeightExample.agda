{-# OPTIONS --safe --without-K #-}
-- n = 5, w = 2: q₁ = 2/5, q₂ = 1/10, q₃ = 0 (`values`); q₂ ≤ q₁² (`sub`).
-- The slice weight instantiates the rooted cluster inequality (`cluster-2`).
module Rational.SliceWeightExample where

open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_; 0ℚ)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (ordered)
open import Rational.SliceWeight 5 2 (s≤s (s≤s z≤n))

q₁ : q 1 ≡ + 2 / 5
q₁ = refl

q₂ : q 2 ≡ + 1 / 10
q₂ = refl

q₃ : q 3 ≡ 0ℚ
q₃ = refl

sub = q-sub 1 1

-- Edges {0, 1} and {1, 2} in a 5-vertex slice of weight 2.
V : Fin 2 → Fin 5 → Bool
V 0F 0F = true
V 0F 1F = true
V 1F 1F = true
V 1F 2F = true
V _ _ = false

import Combinatorics.Components
import Data.Nat.Base
open import Combinatorics.ClusterRooted QP.+-*-commutativeRing ordered V Data.Nat.Base._+_ (Combinatorics.Components.usize V) (Combinatorics.Components.usize-split V) q q-nonneg q-sub

-- One edge: S₁ = 2·q₂ = 1/5; the union {0, 1, 2} has q₃ = 0, so S₂ = 0.
S₁ : S 1 ≡ + 1 / 5
S₁ = refl

S₂ : S 2 ≡ 0ℚ
S₂ = refl

cluster-2 = rooted 2
