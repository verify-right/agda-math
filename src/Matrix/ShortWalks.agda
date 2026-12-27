{-# OPTIONS --safe --without-K #-}
-- On n + 1 vertices, walks of n steps suffice.
--
-- Let R be an idempotent semiring whose 1 is the greatest element. The weight
-- of a walk is the product of its entries (`walk-weight`), and dropping steps
-- can only increase it (`subwalk-⊑`). Every walk has a subwalk with distinct
-- vertices (Graph.Reachability.shortcut), which has at most n steps. So if A
-- has identities, then Aᵏ ⊑ Aⁿ for every k (`short`), and Aⁿ is the free enriched
-- category on A (`power-isFree`). By uniqueness it is the matrix computed by
-- Floyd–Warshall (`power≋closure`).
-- Over (min, +): shortest walks need at most n steps. Over Bool: a reachable
-- vertex is reached in at most n steps.
-- Lean: SimpleGraph.Walk.length_bypass_le_length (Mathlib,
--   Combinatorics/SimpleGraph/Paths.lean), loop erasure without weights.
open import Algebra.Bundles using (IdempotentSemiring)
import Matrix.EnrichedCategory as Enriched
module Matrix.ShortWalks {c ℓ} (R : IdempotentSemiring c ℓ) (bounded : Enriched.Bounded R) where

open IdempotentSemiring R hiding (zero)
open Enriched R hiding (power-isFree)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong) renaming (refl to ≡-refl)
open import Relation.Nullary using (yes; no)
open import Matrix.Closure R bounded using (closure; closure-isFree)

I-off : ∀ {n} {i j : Fin n} → i ≢ j → I i j ≈ 0#
I-off {i = zero} {zero} ne = ⊥-elim (ne ≡-refl)
I-off {i = zero} {suc j} ne = refl
I-off {i = suc i} {zero} ne = refl
I-off {i = suc i} {suc j} ne = I-off (ne ∘ cong suc)

module _ {n} (A : Matrix n n) where
  -- Walks in the complete graph on Fin n.
  open import Graph.Reachability {n} (λ _ _ → ⊤) (λ _ _ → yes tt) public
    using (Walk; stop; step; Subwalk; keep; drop; shortcut; shortcut-subwalk; simple-length)

  walk-weight : ∀ {i j k} → Walk i j k → Carrier
  walk-weight stop = 1#
  walk-weight (step {i} {m} _ w) = A i m * walk-weight w

  subwalk-⊑ : ∀ {i i′ j k k′} {w : Walk i j k} {w′ : Walk i′ j k′} → Subwalk w w′ → walk-weight w ⊑ walk-weight w′
  subwalk-⊑ stop = ⊑-refl
  subwalk-⊑ (keep _ p) = *-mono ⊑-refl (subwalk-⊑ p)
  subwalk-⊑ (drop _ p) = ⊑-trans (*-mono (bounded _) (subwalk-⊑ p)) (⊑-reflexive (*-identityˡ _))

  -- (Aᵏ)(i, j) is the least upper bound of the weights of the walks of length k.
  walk-upper : ∀ {i j k} (w : Walk i j k) → walk-weight w ⊑ (A ^ k) i j
  walk-upper {i} stop = ⊑-reflexive (sym (I-diagonal i))
  walk-upper {i} {j} {suc k} (step {m = m} _ w) = ⊑-trans (*-mono ⊑-refl (walk-upper w)) (sum-upper (λ l → A i l * (A ^ k) l j) m)

  private
    prefixed : ∀ k {i j} x {z} → (∀ (w : Walk i j k) → x * walk-weight w ⊑ z) → x * (A ^ k) i j ⊑ z
    prefixed zero {i} {j} x h with i ≟ j
    ... | yes ≡-refl = ⊑-trans (⊑-reflexive (*-congˡ (I-diagonal i))) (h stop)
    ... | no ne = ⊑-trans (⊑-reflexive (trans (*-congˡ (I-off ne)) (zeroʳ x))) (0-least _)
    prefixed (suc k) {i} {j} x h = ⊑-trans (⊑-reflexive (*-distribˡ-sum x (λ l → A i l * (A ^ k) l j)))
      (sum-least _ (λ l → ⊑-trans (⊑-reflexive (sym (*-assoc x (A i l) ((A ^ k) l j))))
        (prefixed k (x * A i l) (λ w → ⊑-trans (⊑-reflexive (*-assoc x (A i l) (walk-weight w))) (h (step tt w))))))

  walk-least : ∀ k {i j z} → (∀ (w : Walk i j k) → walk-weight w ⊑ z) → (A ^ k) i j ⊑ z
  walk-least k h = ⊑-trans (⊑-reflexive (sym (*-identityˡ _)))
    (prefixed k 1# (λ w → ⊑-trans (⊑-reflexive (*-identityˡ _)) (h w)))

  power-mono : (∀ i → 1# ⊑ A i i) → ∀ {a b} → a ≤ b → A ^ a ⊑ᴹ A ^ b
  power-mono loops {b = zero} z≤n i j = ⊑-refl
  power-mono loops {b = suc b} z≤n i j = ⊑-trans (⊑-reflexive (sym (·-identityˡ I i j)))
    (·-mono {A = I} {A} {I} {A ^ b} (I-least A loops) (power-mono loops {b = b} z≤n) i j)
  power-mono loops {suc a} {suc b} (s≤s p) = ·-mono {A = A} {A} {A ^ a} {A ^ b} (λ _ _ → ⊑-refl) (power-mono loops p)

module _ {n} (A : Matrix (suc n) (suc n)) (loops : ∀ i → 1# ⊑ A i i) where

  short : ∀ k → A ^ k ⊑ᴹ A ^ n
  short k i j = walk-least A k λ w → let _ , w′ , simple = shortcut A w in
    ⊑-trans (subwalk-⊑ A (shortcut-subwalk A w)) (⊑-trans (walk-upper A w′) (power-mono A loops (ℕ.s≤s⁻¹ (simple-length A w′ simple)) i j))

  stable : A ^ suc n ⊑ᴹ A ^ n
  stable = short (suc n)

  power-isFree : IsFree A (A ^ n)
  power-isFree = Enriched.power-isFree R A loops n stable

  power≋closure : A ^ n ≋ closure A
  power≋closure = unique power-isFree (closure-isFree A)
