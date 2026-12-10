{-# OPTIONS --safe --without-K #-}
-- Values f = (3, 0, 1, 0) on four points, threshold a = 1: Markov counting
-- gives 1·#{f ≥ 1} = 2 ≤ Σf = 4 in ℕ. Two tests failing at points 0 and
-- 1, each at most once, leave a good point (the search returns point 2).
module Certificate.GoodWitnessExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Counting using (ordered)
open import Certificate.GoodWitness
open Markov NP.+-*-commutativeSemiring ordered

f : Fin 4 → ℕ
f zero = 3
f (suc zero) = 0
f (suc (suc zero)) = 1
f (suc (suc (suc zero))) = 0

positive : Fin 4 → Bool
positive zero = true
positive (suc zero) = false
positive (suc (suc zero)) = true
positive (suc (suc (suc zero))) = false

markov : 2 ≤ 4
markov = markov-count f positive 1 (λ _ → z≤n) big
  where
  big : ∀ i → positive i ≡ true → 1 ≤ f i
  big zero _ = s≤s z≤n
  big (suc (suc zero)) _ = s≤s z≤n
  big (suc zero) ()
  big (suc (suc (suc zero))) ()

A : Fin 2 → Fin 4 → Bool
A zero zero = true
A zero _ = false
A (suc zero) (suc zero) = true
A (suc zero) _ = false

good : proj₁ (extract A (λ _ → 1) (λ { zero → s≤s z≤n ; (suc zero) → s≤s z≤n }) (s≤s (s≤s (s≤s z≤n)))) ≡ suc (suc zero)
good = refl
