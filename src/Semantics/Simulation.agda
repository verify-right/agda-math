------------------------------------------------------------------------
-- Labelled transition systems, forward simulations and trace inclusion
--
-- An LTS over labels L has states, initial states and labelled steps.
-- A forward simulation R from S to T relates every initial state of S to
-- some initial state of T, and matches every step s —l→ s′ from a related
-- pair by a step t —l→ t′ with s′ R t′.
--
--   * id-sim, ∘-sim : simulations form a category (identity, composition);
--   * traces        : a simulation gives inclusion of finite traces;
--   * invariant-pull: a set of T-states closed under steps and containing
--                     the initial states pulls back along R to such a set
--                     of S-states (what S reaches is related to what T
--                     reaches);
--   * Bisimulation  : R with R and its converse simulations; the
--                     converse of a bisimulation is a bisimulation.
--
-- Only finite traces (safety) are covered: inclusion of infinite or fair
-- traces needs additional assumptions (e.g. no infinite stuttering).
--
-- References: R. Milner, "Communication and Concurrency", Prentice Hall,
-- 1989, Chapter 4 (simulation, bisimulation); N. Lynch and F. Vaandrager,
-- "Forward and backward simulations, part I: untimed systems",
-- Information and Computation 121(2), 1995, doi:10.1006/inco.1995.1134,
-- Theorem 3.10 (forward simulations imply trace inclusion).  Related
-- formalization: categorical-crypto (rev 8c0197db)
-- `CategoricalCrypto.Machines.Sim` (`≲-refl`, `≲-trans`), the functional
-- special case R = graph θ in a symmetric monoidal category.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Semantics.Simulation where

open import Level using (Level; _⊔_; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; Σ-syntax; ∃; _×_; _,_; proj₁; proj₂)
open import Relation.Unary using (Pred; _⊆_)
open import Relation.Binary.Core using (REL; Rel)

private variable
  a s ℓ r : Level

record LTS (L : Set a) s : Set (a ⊔ suc s) where
  field
    State : Set s
    Init  : Pred State s
    Step  : State → L → State → Set s
open LTS

module _ {L : Set a} where

  record Simulation {s₁ s₂} (S : LTS L s₁) (T : LTS L s₂) r
         : Set (a ⊔ s₁ ⊔ s₂ ⊔ suc r) where
    field
      R    : REL (State S) (State T) r
      init : ∀ {x} → Init S x → Σ[ y ∈ State T ] Init T y × R x y
      step : ∀ {x y l x′} → R x y → Step S x l x′ →
             Σ[ y′ ∈ State T ] Step T y l y′ × R x′ y′
  open Simulation

  id-sim : ∀ {s} (S : LTS L s) → Simulation S S s
  id-sim S = record
    { R = λ x y → Lift′ x y
    ; init = λ {x} i → x , i , same
    ; step = λ { {l = l} {x′} same st → x′ , st , same } }
    where
    data Lift′ : State S → State S → Set _ where
      same : ∀ {x} → Lift′ x x

  ∘-sim : ∀ {s₁ s₂ s₃ r₁ r₂} {S : LTS L s₁} {T : LTS L s₂} {U : LTS L s₃} →
          Simulation S T r₁ → Simulation T U r₂ → Simulation S U (s₂ ⊔ r₁ ⊔ r₂)
  ∘-sim {T = T} P Q = record
    { R = λ x z → Σ[ y ∈ State T ] R P x y × R Q y z
    ; init = λ i → let (y , iy , rxy) = init P i
                       (z , iz , ryz) = init Q iy
                   in z , iz , y , rxy , ryz
    ; step = λ (y , rxy , ryz) st →
        let (y′ , sty , rxy′) = step P rxy st
            (z′ , stz , ryz′) = step Q ryz sty
        in z′ , stz , y′ , rxy′ , ryz′ }

  ----------------------------------------------------------------------
  -- Finite traces

  -- Run S x ls x′ : a path from x to x′ with label sequence ls.
  data Run {s} (S : LTS L s) : State S → List L → State S → Set (a ⊔ s) where
    done : ∀ {x} → Run S x [] x
    _∷_  : ∀ {x l x′ ls x″} → Step S x l x′ → Run S x′ ls x″ → Run S x (l ∷ ls) x″

  Trace : ∀ {s} → LTS L s → List L → Set (a ⊔ s)
  Trace S ls = Σ[ x ∈ State S ] Σ[ x′ ∈ State S ] Init S x × Run S x ls x′

  run-sim : ∀ {s₁ s₂ r} {S : LTS L s₁} {T : LTS L s₂} (P : Simulation S T r) →
            ∀ {x y ls x′} → R P x y → Run S x ls x′ →
            Σ[ y′ ∈ State T ] Run T y ls y′ × R P x′ y′
  run-sim P {y = y} rxy done = y , done , rxy
  run-sim P rxy (st ∷ rest) =
    let (y′ , st′ , rxy′) = step P rxy st
        (y″ , rest′ , r″) = run-sim P rxy′ rest
    in y″ , st′ ∷ rest′ , r″

  traces : ∀ {s₁ s₂ r} {S : LTS L s₁} {T : LTS L s₂} → Simulation S T r →
           ∀ {ls} → Trace S ls → Trace T ls
  traces P (x , x′ , ix , run) =
    let (y , iy , rxy) = init P ix
        (y′ , run′ , _) = run-sim P rxy run
    in y , y′ , iy , run′

  ----------------------------------------------------------------------
  -- Inductive invariants

  record Invariant {s} (S : LTS L s) {ℓ} (I : Pred (State S) ℓ)
         : Set (a ⊔ s ⊔ ℓ) where
    field
      initial : Init S ⊆ I
      closed  : ∀ {x l x′} → I x → Step S x l x′ → I x′

  -- Pull back an invariant of T along a simulation.
  invariant-pull : ∀ {s₁ s₂ r ℓ} {S : LTS L s₁} {T : LTS L s₂}
    (P : Simulation S T r) {I : Pred (State T) ℓ} → Invariant T I →
    Invariant S (λ x → Σ[ y ∈ State T ] R P x y × I y)
  invariant-pull P J = record
    { initial = λ ix → let (y , iy , rxy) = init P ix in y , rxy , J.initial iy
    ; closed  = λ (y , rxy , Iy) st →
        let (y′ , st′ , rxy′) = step P rxy st in y′ , rxy′ , J.closed Iy st′ }
    where module J = Invariant J

  -- Invariants hold along every run from an initial state.
  invariant-run : ∀ {s ℓ} {S : LTS L s} {I : Pred (State S) ℓ} → Invariant S I →
                  ∀ {x ls x′} → I x → Run S x ls x′ → I x′
  invariant-run J Ix done = Ix
  invariant-run J Ix (st ∷ rest) = invariant-run J (Invariant.closed J Ix st) rest

  ----------------------------------------------------------------------
  -- Bisimulation

  record Bisimulation {s₁ s₂} (S : LTS L s₁) (T : LTS L s₂) r
         : Set (a ⊔ s₁ ⊔ s₂ ⊔ suc r) where
    field
      forward  : Simulation S T r
    field
      backward-init : ∀ {y} → Init T y → Σ[ x ∈ State S ] Init S x × Simulation.R forward x y
      backward-step : ∀ {x y l y′} → Simulation.R forward x y → Step T y l y′ →
                      Σ[ x′ ∈ State S ] Step S x l x′ × Simulation.R forward x′ y′

    backward : Simulation T S r
    backward = record
      { R = λ y x → Simulation.R forward x y ; init = backward-init ; step = backward-step }

  converse : ∀ {s₁ s₂ r} {S : LTS L s₁} {T : LTS L s₂} →
             Bisimulation S T r → Bisimulation T S r
  converse B = record
    { forward = B.backward
    ; backward-init = Simulation.init B.forward
    ; backward-step = Simulation.step B.forward }
    where module B = Bisimulation B
