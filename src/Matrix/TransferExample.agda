{-# OPTIONS --safe --without-K #-}
-- Cyclic binary words of length 3 with T(a, b) = U^[b]·V^[a ∧ b], U = 2,
-- V = 3: 1 + 3·U + 3·U²V + U³V³ = 1 + 6 + 36 + 216 = 259 = tr T³.
module Matrix.TransferExample where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (_∷_; [])
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Transfer +-*-commutativeSemiring (false ∷ true ∷ []) using (Σ; Σʷ; power; chain)

T : Bool → Bool → ℕ
T a b = (if b then 2 else 1) * (if a ∧ b then 3 else 1)

closed-words : Σ (λ a → Σʷ 2 (λ w → chain T a w a)) ≡ 259
closed-words = refl

trace : Σ (λ a → power T 2 a a) ≡ 259
trace = refl
