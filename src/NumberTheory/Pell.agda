------------------------------------------------------------------------
-- Pell's equation: solutions form a group under multiplication
--
-- In ℤ[√d], (x, y) solves x² − d y² = 1 exactly when x + y√d has norm 1.
-- Since the norm is multiplicative (Ring.QuadraticExtension.norm-*),
-- products and conjugates of solutions are solutions (`product`,
-- `conjugate`), and so are all powers of one solution (`power`): from
-- 3 + 2√2 one obtains (17, 12), (99, 70), … for d = 2.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 17, §5 (Pell's equation); the
-- existence of a nontrivial solution for nonsquare d > 0 (Lagrange) is
-- not proved here.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Data.Integer.Base using (ℤ)

module NumberTheory.Pell (d : ℤ) where

open import Data.Integer.Base using (+_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong₂)
import Ring.QuadraticExtension
module Q = Ring.QuadraticExtension +-*-commutativeRing d
open Q using (Q; _+√_; _⊗_; conj; norm; one)

Solution : Q → Set
Solution x = norm x ≡ + 1

product : ∀ {x y} → Solution x → Solution y → Solution (x ⊗ y)
product {x} {y} sx sy = trans (Q.norm-* x y) (cong₂ _*_ sx sy)

conjugate : ∀ {x} → Solution x → Solution (conj x)
conjugate {x} sx = trans (Q.norm-conj x) sx

power : Q → ℕ → Q
power x zero    = one
power x (suc k) = x ⊗ power x k

one-solution : Solution one
one-solution = law d
  where
  open import Data.Integer.Base using (_-_)
  open import Data.Integer.Tactic.RingSolver using (solve-∀)
  law : ∀ d → + 1 * + 1 - d * (+ 0 * + 0) ≡ + 1
  law = solve-∀

power-solution : ∀ {x} → Solution x → ∀ k → Solution (power x k)
power-solution sx zero    = one-solution
power-solution {x} sx (suc k) = product {x} {power x k} sx (power-solution sx k)
