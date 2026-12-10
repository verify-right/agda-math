{-# OPTIONS --safe --without-K #-}
-- Invariant certificates for finite transition systems.
--
-- States Fin n, transitions R, initial states I and bad states B, all
-- given as Boolean tests. A candidate S ⊆ Fin n is an inductive invariant
-- (`Invariant S`) when it contains I, is closed under R and avoids B; the
-- three conditions are finitely many Boolean tests, so `invariant?`
-- decides them. A passing certificate proves safety: no bad state is
-- reachable from an initial state (`sound`). Conversely the exact
-- reachable set (collecting semantics, `reachable-set`) is an invariant
-- whenever the system is safe (`complete`), so safety is decidable
-- (`safe?`), and every invariant contains the reachable set
-- (`reachable-least`): invariants are the sound overapproximations of the
-- collecting semantics.
-- Reference: Z. Manna, A. Pnueli, Temporal Verification of Reactive
--   Systems: Safety, Springer, 1995, Chapter 1 (inductive invariants).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; T)
module Graph.Invariant {n : ℕ} (R : Fin n → Fin n → Bool) (I B : Fin n → Bool) where

open import Data.Bool.Base using (true; false; _∧_; not)
open import Data.Bool.Properties using (T?)
open import Data.Fin.Properties using (all?; any?)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)
open import Relation.Nullary.Decidable using (_×?_; _→?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅_; _◅◅_) renaming (ε to done)

Edge : Fin n → Fin n → Set
Edge i j = T (R i j)

open import Graph.Reachability Edge (λ i j → T? (R i j)) using (reachable?; preserve)

Reachable : Fin n → Set
Reachable j = ∃ λ i → T (I i) × Star Edge i j

Safe : Set
Safe = ∀ j → Reachable j → ¬ T (B j)

record Invariant (S : Fin n → Bool) : Set where
  field
    initial : ∀ i → T (I i) → T (S i)
    closed : ∀ i j → T (S i) → Edge i j → T (S j)
    avoids : ∀ j → T (S j) → ¬ T (B j)

invariant? : ∀ S → Dec (Invariant S)
invariant? S with all? (λ i → T? (I i) →? T? (S i))
                | all? (λ i → all? (λ j → T? (S i) →? (T? (R i j) →? T? (S j))))
                | all? (λ j → T? (S j) →? ¬? (T? (B j)))
... | yes a | yes b | yes c = yes record { initial = a ; closed = b ; avoids = c }
... | no ¬a | _ | _ = no λ inv → ¬a (Invariant.initial inv)
... | _ | no ¬b | _ = no λ inv → ¬b (Invariant.closed inv)
... | _ | _ | no ¬c = no λ inv → ¬c (Invariant.avoids inv)

-- A certificate proves safety.
sound : ∀ {S} → Invariant S → Safe
sound {S} inv j (i , init , path) =
  Invariant.avoids inv j (preserve (λ k → T (S k)) (λ {a} {b} e s → Invariant.closed inv a b s e) path (Invariant.initial inv i init))

-- The collecting semantics: the exact reachable set.
reachable-set : Fin n → Bool
reachable-set j = does (any? (λ i → T? (I i) ×? reachable? i j))

private
  from-yes′ : ∀ {P : Set} (d : Dec P) → T (does d) → P
  from-yes′ (yes p) _ = p

  to-yes : ∀ {P : Set} (d : Dec P) → P → T (does d)
  to-yes (yes _) _ = _
  to-yes (no ¬p) p = ¬p p

reachable-set-correct : ∀ j → T (reachable-set j) → Reachable j
reachable-set-correct j t = let i , init , path = from-yes′ (any? (λ i → T? (I i) ×? reachable? i j)) t in i , init , path

reachable-set-complete : ∀ j → Reachable j → T (reachable-set j)
reachable-set-complete j r = to-yes (any? (λ i → T? (I i) ×? reachable? i j)) r

-- A safe system has the reachable set as an invariant.
complete : Safe → Invariant reachable-set
complete safe = record
  { initial = λ i init → reachable-set-complete i (i , init , done)
  ; closed = λ i j s e → let a , init , path = reachable-set-correct i s in
      reachable-set-complete j (a , init , path ◅◅ (e ◅ done))
  ; avoids = λ j s → safe j (reachable-set-correct j s) }

safe? : Dec Safe
safe? with invariant? reachable-set
... | yes inv = yes (sound inv)
... | no ¬inv = no λ safe → ¬inv (complete safe)

-- Every invariant contains the reachable states.
reachable-least : ∀ {S} → Invariant S → ∀ j → Reachable j → T (S j)
reachable-least {S} inv j (i , init , path) =
  preserve (λ k → T (S k)) (λ {a} {b} e s → Invariant.closed inv a b s e) path (Invariant.initial inv i init)
