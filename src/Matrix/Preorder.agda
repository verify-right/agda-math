{-# OPTIONS --safe --without-K #-}
-- Preorders on Fin n are the categories enriched in Bool, with ∨ as sum and ∧
-- as product (`enriched⇒preorder`, `preorder⇒enriched`). The order of this
-- semiring is implication (`implies`, `implied`).
-- Reference: F. W. Lawvere, Metric spaces, generalized logic, and closed
--   categories, 1973, https://doi.org/10.1007/BF02924844
module Matrix.Preorder where

open import Algebra.Bundles using (IdempotentSemiring)
open import Data.Bool.Base using (Bool; true; false; T; _∨_; _∧_)
open import Data.Bool.Properties using (∨-∧-isSemiring; ∨-idem)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
import Matrix.EnrichedCategory as Enriched

truth : IdempotentSemiring _ _
truth = record { isIdempotentSemiring = record { isSemiring = ∨-∧-isSemiring ; +-idem = ∨-idem } }

open Enriched truth using (IsEnriched; _⊑_)

implies : ∀ a b → a ⊑ b → T a → T b
implies true b e _ = subst T e tt

implied : ∀ a b → (T a → T b) → a ⊑ b
implied false b h = refl
implied true true h = refl
implied true false h with () ← h tt

IsPreorder : ∀ {n} → (Fin n → Fin n → Bool) → Set
IsPreorder r = (∀ i → T (r i i)) × (∀ i k j → T (r i k) → T (r k j) → T (r i j))

enriched⇒preorder : ∀ {n} {r : Fin n → Fin n → Bool} → IsEnriched r → IsPreorder r
enriched⇒preorder {r = r} e = (λ i → subst T (IsEnriched.identity e i) tt)
  , λ i k j p q → implies (r i k ∧ r k j) (r i j) (IsEnriched.compose e i k j) (both (r i k) (r k j) p q)
  where
  both : ∀ a b → T a → T b → T (a ∧ b)
  both true true _ _ = tt

preorder⇒enriched : ∀ {n} {r : Fin n → Fin n → Bool} → IsPreorder r → IsEnriched r
preorder⇒enriched {r = r} (loop , trans) = record
  { identity = λ i → holds (r i i) (loop i)
  ; compose = λ i k j → implied (r i k ∧ r k j) (r i j) (λ p → split (r i k) (r k j) p (trans i k j)) }
  where
  holds : ∀ a → T a → true ≡ a
  holds true _ = refl
  split : ∀ a b {C : Set} → T (a ∧ b) → (T a → T b → C) → C
  split true true _ h = h tt tt
