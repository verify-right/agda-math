------------------------------------------------------------------------
-- Deciding inductive invariants of finite transition systems
--
-- For a deterministic system on Fin n with initial state s₀ and a
-- decidable candidate invariant I, `check` decides whether I is
-- inductive (I s₀, and I s → I (step s) for all s).  It returns either a
-- proof or a counterexample: a state s with I s but ¬ I (step s), or the
-- failure of I s₀.  An inductive invariant holds on every reachable
-- state (`holds`).  The checker enumerates states, so it is a proof-
-- producing decision procedure, not a heuristic.
--
-- Reference: R. W. Floyd, "Assigning meanings to programs", 1967
-- (inductive assertions); A. R. Bradley and Z. Manna, "The Calculus of
-- Computation", Springer, 2007, §5.2 (inductive invariants).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)

module Semantics.InvariantCheck {n : ℕ} (step : Fin n → Fin n) (s₀ : Fin n) where

open import Data.Fin.Properties using (all?; ¬∀⟶∃¬)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_→-dec_)
open import Relation.Unary using (Pred; Decidable)

iterate : ℕ → Fin n → Fin n
iterate zero    s = s
iterate (suc k) s = iterate k (step s)

record Inductive {p} (I : Pred (Fin n) p) : Set p where
  field
    initial : I s₀
    closed  : ∀ s → I s → I (step s)

data Counterexample {p} (I : Pred (Fin n) p) : Set p where
  bad-start : ¬ I s₀ → Counterexample I
  bad-step  : ∀ s → I s → ¬ I (step s) → Counterexample I

check : ∀ {p} {I : Pred (Fin n) p} → Decidable I → Inductive I ⊎ Counterexample I
check {I = I} I? with I? s₀
... | no ¬i = inj₂ (bad-start ¬i)
... | yes i with all? (λ s → I? s →-dec I? (step s))
...   | yes cl = inj₁ (record { initial = i ; closed = cl })
...   | no ¬cl = let (s , ¬imp) = ¬∀⟶∃¬ n _ (λ s → I? s →-dec I? (step s)) ¬cl
                 in inj₂ (witness s ¬imp)
  where
  witness : ∀ s → ¬ (I s → I (step s)) → Counterexample I
  witness s ¬imp with I? s | I? (step s)
  ... | yes is | yes ist = Data.Empty.⊥-elim (¬imp (λ _ → ist))
    where import Data.Empty
  ... | yes is | no ¬ist = bad-step s is ¬ist
  ... | no ¬is | _       = Data.Empty.⊥-elim (¬imp (λ is → Data.Empty.⊥-elim (¬is is)))
    where import Data.Empty

holds : ∀ {p} {I : Pred (Fin n) p} → Inductive I → ∀ k → I (iterate k s₀)
holds {I = I} ind k = go k s₀ (Inductive.initial ind)
  where
  go : ∀ k s → I s → I (iterate k s)
  go zero    s i = i
  go (suc k) s i = go k (step s) (Inductive.closed ind s i)
