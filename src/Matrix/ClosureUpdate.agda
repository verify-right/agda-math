{-# OPTIONS --safe --without-K #-}
-- Updating shortest distances when edges are added.
--
-- R is an idempotent semiring whose 1 is the greatest element, as in
-- Matrix.Closure: ℕ with ∞ under (min, +) gives distances, Bool reachability.
--
-- The free enriched category is left adjoint to the inclusion of enriched
-- categories into matrices (`galois`). Hence it is monotone and idempotent, and
--   closure (A + B) = closure (closure A + B)          (`closure-⊞`).
-- For one new edge u → v of weight w no closure is needed. If C is free on A,
--   C(i, j) + C(i, u) · w · C(v, j)
-- is free on A with that edge (`add-isFree`): n² entries, each from two products,
-- because a shortest path uses the new edge at most once.
-- Reference: F. W. Lawvere, Metric spaces, generalized logic, and closed
--   categories, Rend. Sem. Mat. Fis. Milano 43 (1973),
--   https://doi.org/10.1007/BF02924844 (distances as enriched categories).
open import Algebra.Bundles using (IdempotentSemiring)
import Matrix.EnrichedCategory as Enriched
module Matrix.ClosureUpdate {c ℓ} (R : IdempotentSemiring c ℓ) (bounded : Enriched.Bounded R) where

open IdempotentSemiring R hiding (zero)
open Enriched R
open import Matrix.Closure R bounded using (skip; product-least; closure; closure-isFree)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (_⊔_)
open import Relation.Binary.Bundles using (Preorder)
open import Relation.Binary.Construct.On as On using ()
open import Order.GaloisConnection using (Galois; IsJoin)

module _ (n : ℕ) where

  matrices : Preorder c ℓ ℓ
  matrices = record
    { Carrier = Matrix n n ; _≈_ = _≋_ ; _≲_ = _⊑ᴹ_
    ; isPreorder = record
      { isEquivalence = record { refl = λ _ _ → refl ; sym = λ e i j → sym (e i j) ; trans = λ e f i j → trans (e i j) (f i j) }
      ; reflexive = λ e i j → ⊑-reflexive (e i j)
      ; trans = λ e f i j → ⊑-trans (e i j) (f i j) } }

  categories : Preorder (c ⊔ ℓ) ℓ ℓ
  categories = On.preorder matrices (proj₁ {A = Matrix n n} {B = IsEnriched})

  galois : Galois matrices categories
  galois = record
    { α = λ A → closure A , enriched (closure-isFree A)
    ; γ = proj₁
    ; α-cong = λ {A} {B} e i j → ⊑-antisym (mono (λ i j → ⊑-reflexive (e i j)) i j) (mono (λ i j → ⊑-reflexive (sym (e i j))) i j)
    ; γ-cong = λ e → e
    ; to = λ {A} p i j → ⊑-trans (unit (closure-isFree A) i j) (p i j)
    ; from = λ {A} {D} → least (closure-isFree A) (proj₂ D) }
    where
    open IsFree
    mono : ∀ {A B} → A ⊑ᴹ B → closure A ⊑ᴹ closure B
    mono {A} {B} e = least (closure-isFree A) (enriched (closure-isFree B)) (λ i j → ⊑-trans (e i j) (unit (closure-isFree B) i j))

  ⊞-isJoin : ∀ (A B : Matrix n n) → IsJoin matrices A B (A ⊞ B)
  ⊞-isJoin A B = record
    { left = λ i j → +-upperˡ _ _ ; right = λ i j → +-upperʳ _ _ ; least = λ e f i j → +-least (e i j) (f i j) }

module _ {n} where
  private module G = Galois (galois n)

  closure-mono : ∀ {A B : Matrix n n} → A ⊑ᴹ B → closure A ⊑ᴹ closure B
  closure-mono {A} {B} = G.closure-mono {A} {B}

  closure-idempotent : ∀ (A : Matrix n n) → closure (closure A) ≋ closure A
  closure-idempotent A i j = ⊑-antisym (G.closure-idempotent A i j) (G.unit (closure A) i j)

  closure-⊞ : ∀ (A B : Matrix n n) → closure (A ⊞ B) ≋ closure (closure A ⊞ B)
  closure-⊞ A B i j = ⊑-antisym (proj₁ both i j) (proj₂ both i j)
    where both = G.closure-∨ (⊞-isJoin n A B) (⊞-isJoin n (closure A) B)

  -- The matrix with the single entry w at (u, v).
  edge : Fin n → Fin n → Carrier → Matrix n n
  edge u v w i j = I i u * w * I v j

  add : Fin n → Fin n → Carrier → Matrix n n → Matrix n n
  add u v w C i j = C i j + C i u * w * C v j

  add-isFree : ∀ u v w {A C} → IsFree A C → IsFree (A ⊞ edge u v w) (add u v w C)
  add-isFree u v w {A} {C} p = record
    { enriched = record
      { identity = λ i → ⊑-trans (identity i) (+-upperˡ _ _)
      ; compose = λ i k j → product-least
          (⊑-trans (compose i k j) (+-upperˡ _ _))
          (new (⊑-trans (⊑-reflexive (trans (sym (*-assoc _ _ _)) (*-congʳ (sym (*-assoc _ _ _)))))
                        (*-mono (*-mono (compose i k u) ⊑-refl) ⊑-refl)))
          (new (⊑-trans (⊑-reflexive (*-assoc _ _ _)) (*-mono ⊑-refl (compose v k j))))
          (new (twice (C i u * w) (C v k) (C k u * w) (C v j))) }
    ; unit = λ i j → +-least (⊑-trans (unit i j) (+-upperˡ _ _)) (new (*-mono (*-mono (I⊑ i u) ⊑-refl) (I⊑ v j)))
    ; least = λ {D} cat e i j → +-least
        (least cat (λ i j → ⊑-trans (+-upperˡ _ _) (e i j)) i j)
        (through cat (λ i j → least cat (λ i j → ⊑-trans (+-upperˡ _ _) (e i j)) i j)
                     (⊑-trans new-edge (⊑-trans (+-upperʳ _ _) (e u v))) i j) }
    where
    open IsFree p
    open IsEnriched enriched
    new : ∀ {i j x} → x ⊑ C i u * w * C v j → x ⊑ add u v w C i j
    new q = ⊑-trans q (+-upperʳ _ _)

    -- A path that uses the new edge twice may skip what lies between.
    twice : ∀ a b c d → (a * b) * (c * d) ⊑ a * d
    twice a b c d = ⊑-trans (⊑-reflexive (trans (sym (*-assoc _ _ _)) (*-congʳ (*-assoc _ _ _)))) (skip a (b * c) d)

    new-edge : w ⊑ edge u v w u v
    new-edge = ⊑-reflexive (sym (trans (*-cong (trans (*-congʳ (I-diagonal u)) (*-identityˡ w)) (I-diagonal v)) (*-identityʳ w)))

    through : ∀ {D} → IsEnriched D → C ⊑ᴹ D → w ⊑ D u v → ∀ i j → C i u * w * C v j ⊑ D i j
    through cat e h i j = ⊑-trans (*-mono (⊑-trans (*-mono (e i u) h) (IsEnriched.compose cat i u v)) (e v j)) (IsEnriched.compose cat i v j)

  -- The new distances, from the old ones.
  closure-edge : ∀ u v w (A : Matrix n n) → closure (A ⊞ edge u v w) ≋ add u v w (closure A)
  closure-edge u v w A = unique (closure-isFree (A ⊞ edge u v w)) (add-isFree u v w (closure-isFree A))
