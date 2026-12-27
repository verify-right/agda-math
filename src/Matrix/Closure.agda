{-# OPTIONS --safe --without-K #-}
-- The Floyd–Warshall algorithm computes free enriched categories.
--
-- Let R be an idempotent semiring whose 1 is the greatest element: Bool, or
-- ℕ with ∞ under (min, +). The step at a vertex k is
--   step k C (i, j) = C(i, j) + C(i, k) · C(k, j).
-- After it, C composes through k: C(i, k) · C(k, j) ⊑ C(i, j) (`step-new`),
-- because a detour C(k, k) is below 1. Later steps preserve this property
-- (`step-old`). After a step at every vertex, C composes through all vertices,
-- so it is an enriched category. Every category above C stays above
-- (`step-least`), so the result is the least one (`closure-isFree`).
-- The proof uses no walks. It allows the vertices in any order and with
-- repetitions; uniqueness of the free category shows that the result does not
-- depend on the order (`order-irrelevant`).
-- Reference: D. J. Lehmann, Algebraic structures for transitive closure,
--   Theoret. Comput. Sci. 4 (1977), https://doi.org/10.1016/0304-3975(77)90056-1;
--   R. W. Floyd, Algorithm 97: Shortest path, Comm. ACM 5 (1962),
--   https://doi.org/10.1145/367766.368168.
open import Algebra.Bundles using (IdempotentSemiring)
import Matrix.EnrichedCategory as Enriched
module Matrix.Closure {c ℓ} (R : IdempotentSemiring c ℓ) (bounded : Enriched.Bounded R) where

open IdempotentSemiring R hiding (zero)
open Enriched R
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; foldr; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)

-- A factor in the middle of a product can be dropped.
skip : ∀ x a y → x * a * y ⊑ x * y
skip x a y = *-mono (⊑-trans (*-mono ⊑-refl (bounded a)) (⊑-reflexive (*-identityʳ x))) ⊑-refl

private
  skipʳ : ∀ x a y → x * (a * y) ⊑ x * y
  skipʳ x a y = ⊑-trans (⊑-reflexive (sym (*-assoc x a y))) (skip x a y)

  skip₂ : ∀ x a b y → (x * a) * (b * y) ⊑ x * y
  skip₂ x a b y = ⊑-trans (skipʳ (x * a) b y) (skip x a y)

  product-least : ∀ {a b c d z} → a * c ⊑ z → a * d ⊑ z → b * c ⊑ z → b * d ⊑ z → (a + b) * (c + d) ⊑ z
  product-least {a} {b} {c} {d} ac ad bc bd = ⊑-trans (⊑-reflexive (distribʳ (c + d) a b))
    (+-least (⊑-trans (⊑-reflexive (distribˡ a c d)) (+-least ac ad)) (⊑-trans (⊑-reflexive (distribˡ b c d)) (+-least bc bd)))

module _ {n} where

  Through : Fin n → Matrix n n → Set _
  Through k C = ∀ i j → C i k * C k j ⊑ C i j

  step : Fin n → Matrix n n → Matrix n n
  step k C i j = C i j + C i k * C k j

  step-above : ∀ k C → C ⊑ᴹ step k C
  step-above k C i j = +-upperˡ _ _

  step-new : ∀ k C → Through k (step k C)
  step-new k C i j = ⊑-trans
    (product-least ⊑-refl (skipʳ (C i k) (C k k) (C k j)) (skip (C i k) (C k k) (C k j)) (skip₂ (C i k) (C k k) (C k k) (C k j)))
    (+-upperʳ _ _)

  step-old : ∀ k l C → Through l C → Through l (step k C)
  step-old k l C t i j = product-least
    (⊑-trans (t i j) (+-upperˡ _ _))
    (via (⊑-trans (⊑-reflexive (sym (*-assoc _ _ _))) (*-mono (t i k) ⊑-refl)))
    (via (⊑-trans (⊑-reflexive (*-assoc _ _ _)) (*-mono ⊑-refl (t k j))))
    (via (skip₂ (C i k) (C k l) (C l k) (C k j)))
    where
    via : ∀ {x} → x ⊑ C i k * C k j → x ⊑ step k C i j
    via p = ⊑-trans p (+-upperʳ _ _)

  step-least : ∀ k {C D} → IsEnriched D → C ⊑ᴹ D → step k C ⊑ᴹ D
  step-least k cat e i j = +-least (e i j) (⊑-trans (*-mono (e i k) (e k j)) (IsEnriched.compose cat i k j))

  -- Steps at a list of vertices, the last one first.
  run : List (Fin n) → Matrix n n → Matrix n n
  run ks C = foldr step C ks

  run-above : ∀ ks C → C ⊑ᴹ run ks C
  run-above [] C i j = ⊑-refl
  run-above (k ∷ ks) C i j = ⊑-trans (run-above ks C i j) (step-above k (run ks C) i j)

  run-through : ∀ ks C {k} → k ∈ ks → Through k (run ks C)
  run-through (k ∷ ks) C (here ≡-refl) = step-new k (run ks C)
  run-through (k ∷ ks) C {l} (there p) = step-old k l (run ks C) (run-through ks C p)

  run-least : ∀ ks {C D} → IsEnriched D → C ⊑ᴹ D → run ks C ⊑ᴹ D
  run-least [] cat e = e
  run-least (k ∷ ks) cat e = step-least k cat (run-least ks cat e)

  -- Steps at every vertex, starting from I + A.
  run-isFree : ∀ ks → (∀ k → k ∈ ks) → ∀ A → IsFree A (run ks (I ⊞ A))
  run-isFree ks all A = record
    { enriched = record
      { identity = λ i → ⊑-trans (⊑-trans (⊑-reflexive (sym (I-diagonal i))) (+-upperˡ _ _)) (run-above ks (I ⊞ A) i i)
      ; compose = λ i k j → run-through ks (I ⊞ A) (all k) i j }
    ; unit = λ i j → ⊑-trans (+-upperʳ _ _) (run-above ks (I ⊞ A) i j)
    ; least = λ cat e → run-least ks cat (λ i j → +-least (IsEnriched.I⊑ cat i j) (e i j)) }

  closure : Matrix n n → Matrix n n
  closure A = run (allFin n) (I ⊞ A)

  closure-isFree : ∀ A → IsFree A (closure A)
  closure-isFree = run-isFree (allFin n) ∈-allFin

  order-irrelevant : ∀ ks → (∀ k → k ∈ ks) → ∀ A → run ks (I ⊞ A) ≋ closure A
  order-irrelevant ks all A = unique (run-isFree ks all A) (closure-isFree A)
