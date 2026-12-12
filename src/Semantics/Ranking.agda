------------------------------------------------------------------------
-- Termination certificates by ranking functions
--
-- A partial step function step : S → Maybe S (nothing = halted) has a
-- ranking function rank : S → ℕ if every step strictly decreases rank.
-- Then
--
--   * bounded   : every run from x has at most rank x steps;
--   * halt      : running x terminates in a halted state, computed by
--                 structural recursion on the rank (no fuel guess);
--   * halt-reach: that state is reachable from x and halted.
--
-- This separates the termination argument (a certificate checked once
-- per step) from the computation, and gives a resource bound.
--
-- References: R. W. Floyd, "Assigning meanings to programs", Proc.
-- Symposia in Applied Mathematics 19, 1967 (well-founded measures for
-- termination); A. M. Turing, "Checking a large routine", 1949.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Semantics.Ranking where

open import Level using (Level)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module _ {s} {S : Set s} (step : S → Maybe S) (rank : S → ℕ)
         (decrease : ∀ {x y} → step x ≡ just y → rank y < rank x) where

  -- Reach n x y : y is reached from x in exactly n steps.
  data Reach : ℕ → S → S → Set s where
    here  : ∀ {x} → Reach 0 x x
    there : ∀ {n x y z} → step x ≡ just y → Reach n y z → Reach (suc n) x z

  Halted : S → Set s
  Halted x = step x ≡ nothing

  bounded : ∀ {n x y} → Reach n x y → n ≤ rank x
  bounded here = z≤n
  bounded (there st r) = ℕP.≤-trans (s≤s (bounded r)) (decrease st)

  private
    go : ∀ x (m : Maybe S) → step x ≡ m → (b : ℕ) → rank x < b →
         Σ[ y ∈ S ] Σ[ n ∈ ℕ ] Reach n x y × Halted y
    go x nothing  eq _       _   = x , 0 , here , eq
    go x (just y) eq (suc b) r<b =
      let (z , n , r , h) = go y (step y) refl b (ℕP.≤-trans (decrease eq) (ℕP.≤-pred r<b))
      in z , suc n , there eq r , h

  halt : ∀ x → Σ[ y ∈ S ] Σ[ n ∈ ℕ ] Reach n x y × Halted y
  halt x = go x (step x) refl (suc (rank x)) ℕP.≤-refl
