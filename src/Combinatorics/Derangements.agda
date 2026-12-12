{-# OPTIONS --safe --without-K #-}
-- Derangement numbers.
--
-- D(n) counts permutations of n letters without fixed points. Removing the
-- image of the last letter gives Euler's recurrence
--   D(0) = 1, D(1) = 0, D(n + 2) = (n + 1)·(D(n + 1) + D(n))     (`D`),
-- taken as the definition here (the bijection with permutations is not
-- formalized). Then
--   D(n + 1) = (n + 1)·D(n) + (−1)ⁿ⁺¹                            (`alternating`),
-- whose unfolding is the inclusion–exclusion formula
-- D(n) = Σ_{k ≤ n} (−1)ᵏ n!/k! (not formalized here).
-- Reference: L. Comtet, Advanced Combinatorics (1974), §4.2;
-- OEIS A000166.
module Combinatorics.Derangements where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _*_; 1ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality

D : ℕ → ℕ
D zero = 1
D (suc zero) = 0
D (suc (suc n)) = suc n ℕ.* (D (suc n) ℕ.+ D n)

-- (−1)ⁿ.
sign : ℕ → ℤ
sign zero = 1ℤ
sign (suc n) = - sign n

alternating : ∀ n → + D (suc n) ≡ + suc n * + D n + sign (suc n)
alternating zero = refl
alternating (suc n) = begin
  + (suc n ℕ.* (D (suc n) ℕ.+ D n))
    ≡⟨ trans (ZP.pos-* (suc n) _) (cong (+ suc n *_) (ZP.pos-+ (D (suc n)) (D n))) ⟩
  + suc n * (+ D (suc n) + + D n)
    ≡⟨ cong (λ t → + suc n * (t + + D n)) (alternating n) ⟩
  + suc n * ((+ suc n * + D n + sign (suc n)) + + D n)
    ≡⟨ arith (+ suc n) (+ D n) (sign (suc n)) ⟩
  (+ suc n + 1ℤ) * ((+ suc n * + D n + sign (suc n))) + - sign (suc n)
    ≡⟨ cong₂ (λ a b → a * b + - sign (suc n)) (ZP.+-comm (+ suc n) 1ℤ) (sym (alternating n)) ⟩
  + suc (suc n) * + D (suc n) + sign (suc (suc n)) ∎
  where
  open ≡-Reasoning
  arith : ∀ m d s → m * ((m * d + s) + d) ≡ (m + 1ℤ) * (m * d + s) + - s
  arith = solve-∀

private
  _ : D 5 ≡ 44
  _ = refl
