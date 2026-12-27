{-# OPTIONS --safe --without-K #-}
-- One walk theorem, `power-walks` of Matrix.Walks, over two semirings, for the
-- graph 0 → 1, 0 → 2, 1 → 2, 2 → 2: over ℕ it counts walks, over Bool it tells
-- whether one exists. Algebra.MinPlus has the least weight of a walk.
module Matrix.WalksExample where

open import Data.Bool.Base using (Bool; true; false; T; _∨_; _∧_)
open import Data.Bool.Properties using (∨-∧-isSemiring; ∨-idem)
open import Algebra.Bundles using (IdempotentSemiring)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-semiring)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Data.Unit.Base using (tt)
import Matrix.Walks as Walks
import Matrix.EnrichedCategory as Enriched

edge : Fin 3 → Fin 3 → Bool
edge 0F 1F = true
edge 0F 2F = true
edge 1F 2F = true
edge 2F 2F = true
edge _ _ = false

module Count = Walks +-*-semiring

count : Bool → ℕ
count true = 1
count false = 0

-- The walks 0 → 1 → 2 → 2 and 0 → 2 → 2 → 2.
walks-0-2 : (Count._^_ (λ i j → count (edge i j)) 3) 0F 2F ≡ 2
walks-0-2 = refl

truth : IdempotentSemiring _ _
truth = record { isIdempotentSemiring = record { isSemiring = ∨-∧-isSemiring ; +-idem = ∨-idem } }

module Reach = Enriched truth

no-walk-back : (edge Reach.^ 3) 2F 0F ≡ false
no-walk-back = refl

-- A category enriched in Bool is a preorder.
IsPreorder : ∀ {n} → (Fin n → Fin n → Bool) → Set
IsPreorder r = (∀ i → T (r i i)) × (∀ i k j → T (r i k) → T (r k j) → T (r i j))

enriched⇒preorder : ∀ {n} {r : Fin n → Fin n → Bool} → Reach.IsEnriched r → IsPreorder r
enriched⇒preorder {r = r} e = (λ i → subst T (Reach.IsEnriched.identity e i) tt)
  , λ i k j p q → join (r i k) (r k j) (r i j) (Reach.IsEnriched.compose e i k j) p q
  where
  join : ∀ a b c → (a ∧ b) ∨ c ≡ c → T a → T b → T c
  join true true c e _ _ = subst T e tt

preorder⇒enriched : ∀ {n} {r : Fin n → Fin n → Bool} → IsPreorder r → Reach.IsEnriched r
preorder⇒enriched {r = r} (loop , trans) = record
  { identity = λ i → holds (r i i) (loop i)
  ; compose = λ i k j → below (r i k) (r k j) (r i j) (trans i k j) }
  where
  holds : ∀ a → T a → true ≡ a
  holds true _ = refl
  below : ∀ a b c → (T a → T b → T c) → (a ∧ b) ∨ c ≡ c
  below true true c h = holds c (h tt tt)
  below true false c h = refl
  below false b c h = refl
