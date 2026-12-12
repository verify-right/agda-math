------------------------------------------------------------------------
-- Monotonic state and stable predicates
--
-- If every step of a labelled transition system increases the state in a
-- preorder ≤ (e.g. a log that only grows, a counter, a set of granted
-- capabilities), then a run ends above its start (`run-monotone`).  A
-- predicate is stable if it is upward closed; a stable predicate that
-- holds once holds for the rest of every run (`witnessed`).  This is the
-- reasoning principle behind "witness" tokens for monotonic state:
-- facts about the past can be relied on later without re-checking.
-- Reuses Semantics.Simulation.Run.
--
-- Reference: D. Ahman, C. Fournet, C. Hriţcu, K. Maillard, A. Rastogi
-- and N. Swamy, "Recalling a witness: foundations and applications of
-- monotonic state", POPL 2018, doi:10.1145/3158153.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Semantics.MonotoneState where

open import Level using (Level; _⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Unary using (Pred)
open import Semantics.Simulation using (LTS; Run; done; _∷_)

module _ {a s ℓ} {L : Set a} (S : LTS L s)
  (_≤_ : Rel (LTS.State S) ℓ)
  (≤-refl : ∀ {x} → x ≤ x)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (increasing : ∀ {x l y} → LTS.Step S x l y → x ≤ y) where

  run-monotone : ∀ {x ls y} → Run S x ls y → x ≤ y
  run-monotone done         = ≤-refl
  run-monotone (st ∷ rest) = ≤-trans (increasing st) (run-monotone rest)

  Stable : ∀ {p} → Pred (LTS.State S) p → Set _
  Stable P = ∀ {x y} → x ≤ y → P x → P y

  witnessed : ∀ {p} {P : Pred (LTS.State S) p} → Stable P →
              ∀ {x ls y} → P x → Run S x ls y → P y
  witnessed stable px run = stable (run-monotone run) px
