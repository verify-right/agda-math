{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₂ the program (x, y) := (y, x), started at (0, 1), keeps
-- x + y − 1 = 0, and this invariant implies the safety property x·y = 0.
-- The candidate invariant x = 0 holds initially but escapes at (0, 1),
-- whose successor is (1, 0).
module Semantics.PolynomialInvariantExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Base as V
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

inverse₂ : ∀ y → ¬ y ≡ 0F → ∃ λ z → CommutativeRing._*_ 𝔽₂ y z ≡ 1F
inverse₂ 0F ne = ⊥-elim (ne refl)
inverse₂ 1F _ = 1F , refl

open import Certificate.Macaulay (CommutativeRing.isCommutativeRing 𝔽₂) using (SPoly)
open import Semantics.PolynomialInvariant (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂

swap : Fin 2 → SPoly 2
swap 0F = (1F , 0 ∷ 1 ∷ []) ∷ []
swap 1F = (1F , 1 ∷ 0 ∷ []) ∷ []

start : Vec (Fin 2) 2
start = 0F ∷ 1F ∷ []

sum-one xy x-zero : SPoly 2
sum-one = (1F , 1 ∷ 0 ∷ []) ∷ (1F , 0 ∷ 1 ∷ []) ∷ (1F , 0 ∷ 0 ∷ []) ∷ []   -- x + y + 1 = x + y − 1
xy = (1F , 1 ∷ 1 ∷ []) ∷ []
x-zero = (1F , 1 ∷ 0 ∷ []) ∷ []

module Good = System {s = 1} swap start (λ _ → sum-one) xy
module Bad = System {s = 1} swap start (λ _ → x-zero) xy

-- Plain pattern-matching functions on the result (a `with` on `verify`
-- inside the example exhausted the type checker's heap).
verified? : ∀ {A B : Set} → A ⊎ B → Bool
verified? (inj₁ _) = true
verified? (inj₂ _) = false

good : verified? Good.verify ≡ true
good = refl

escaping : Bad.Verified ⊎ Bad.Counterexample → List (Fin 2)
escaping (inj₂ (Bad.escapes x _ _)) = V.toList x
escaping _ = []

bad : escaping Bad.verify ≡ 0F ∷ 1F ∷ []
bad = refl
