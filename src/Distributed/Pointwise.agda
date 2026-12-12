------------------------------------------------------------------------
-- Pointwise join-semilattices: vector clocks and grow-only counters
--
-- If L is a bounded join-semilattice, so is I → L with the pointwise
-- order, join and bottom (`pointwise`).  For L = (ℕ, ≤, max, 0) and
-- I = Fin n this is the lattice of vector clocks, and the grow-only
-- counter (G-Counter) CRDT: replica i increments its own entry, merge
-- is the pointwise maximum, and the value is the sum of the entries.
-- Convergence of G-Counters is Distributed.StateCRDT applied to this
-- lattice.
--
-- Pointwise equality is used, so no function extensionality is needed.
--
-- References: C. J. Fidge, "Timestamps in message-passing systems that
-- preserve the partial ordering", 1988, and F. Mattern, "Virtual time and
-- global states of distributed systems", 1989 (vector clocks);
-- M. Shapiro et al., "A comprehensive study of convergent and commutative
-- replicated data types", INRIA RR-7506, 2011, Specification 6 (state-
-- based G-Counter).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Distributed.Pointwise where

open import Level using (Level; _⊔_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.Lattice.Bundles using (BoundedJoinSemilattice)

pointwise : ∀ {i c ℓ₁ ℓ₂} (I : Set i) → BoundedJoinSemilattice c ℓ₁ ℓ₂ →
            BoundedJoinSemilattice (i ⊔ c) (i ⊔ ℓ₁) (i ⊔ ℓ₂)
pointwise I L = record
  { Carrier = I → Carrier
  ; _≈_ = λ f g → ∀ i → f i ≈ g i
  ; _≤_ = λ f g → ∀ i → f i ≤ g i
  ; _∨_ = λ f g i → f i ∨ g i
  ; ⊥ = λ _ → ⊥
  ; isBoundedJoinSemilattice = record
    { isJoinSemilattice = record
      { isPartialOrder = record
        { isPreorder = record
          { isEquivalence = record
            { refl = λ _ → Eq.refl ; sym = λ p i → Eq.sym (p i)
            ; trans = λ p q i → Eq.trans (p i) (q i) }
          ; reflexive = λ p i → reflexive (p i)
          ; trans = λ p q i → trans (p i) (q i) }
        ; antisym = λ p q i → antisym (p i) (q i) }
      ; supremum = λ f g →
          (λ i → x≤x∨y (f i) (g i)) , (λ i → y≤x∨y (f i) (g i)) ,
          (λ h p q i → ∨-least (p i) (q i)) }
    ; minimum = λ f i → minimum (f i) } }
  where open BoundedJoinSemilattice L
