{-# OPTIONS --safe --without-K #-}
-- Vertices 0, 1 of colour 0 (a weight-1 slice of size 2) and vertex 2 of
-- colour 1 (weight 1 of size 1), sampled independently; edges {0, 1} and
-- {1, 2}. Inclusion weights: {0, 1} has q₀(2)·q₁(0) = 0, {1, 2} has
-- q₀(1)·q₁(1) = 1/2, so S₁ = 1/2 (`S₁`); the rooted inequality applies
-- (`cluster-2`).
module Combinatorics.ColouredUnionExample where

open import Data.Nat.Base as ℕ using (ℕ; s≤s; z≤n)
open import Data.Rational.Base using (ℚ; ½)
import Data.Rational.Base
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (ordered)
import Rational.SliceWeight as SW

V : Fin 2 → Fin 3 → Bool
V 0F 2F = false
V 0F _ = true
V 1F 0F = false
V 1F _ = true

col : Fin 3 → Fin 2
col 2F = 1F
col _ = 0F

qs : Fin 2 → ℕ → ℚ
qs 0F = SW.q 2 1 (s≤s z≤n)
qs 1F = SW.q 1 1 (s≤s z≤n)

qs-nonneg : ∀ i t → Data.Rational.Base._≤_ Data.Rational.Base.0ℚ (qs i t)
qs-nonneg 0F = SW.q-nonneg 2 1 (s≤s z≤n)
qs-nonneg 1F = SW.q-nonneg 1 1 (s≤s z≤n)

qs-sub : ∀ i a b → Data.Rational.Base._≤_ (qs i (a ℕ.+ b)) (Data.Rational.Base._*_ (qs i a) (qs i b))
qs-sub 0F = SW.q-sub 2 1 (s≤s z≤n)
qs-sub 1F = SW.q-sub 1 1 (s≤s z≤n)

open import Combinatorics.ColouredUnion V col
open Product QP.+-*-commutativeRing ordered using (Q; Q-nonneg; Q-sub)

open import Combinatorics.ClusterRooted QP.+-*-commutativeRing ordered V _⊕_ cwt cwt-split
  (Q qs qs-nonneg qs-sub) (Q-nonneg qs qs-nonneg qs-sub) (Q-sub qs qs-nonneg qs-sub)

S₁ : S 1 ≡ ½
S₁ = refl

cluster-2 = rooted 2
