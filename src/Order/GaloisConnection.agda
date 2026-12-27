------------------------------------------------------------------------
-- Galois connections between preorders, and abstract interpretation
--
-- A Galois connection α ⊣ γ between preorders C (concrete) and A
-- (abstract) is a pair of maps with  α c ≤ a  ⇔  c ≤ γ a.
--
--   * unit, counit, α-mono, γ-mono : the standard consequences;
--   * closure : γ ∘ α is extensive, monotone and idempotent (a closure
--     operator on C);
--   * closure-∨ : closure (x ∨ y) = closure (closure x ∨ y);
--   * compose : Galois connections compose;
--   * Concretisation.Abstraction.invariant (needs only a monotone γ):
--     if F♯ soundly abstracts F (F ∘ γ ≤ γ ∘ F♯) and
--     F♯ a ≤ a, then F (γ a) ≤ γ a.  Thus a post-fixed point found by
--     abstract iteration is a concrete inductive invariant, and it bounds
--     every least fixed point of F (with Order.LeastFixedPoint.least).
--
-- The connection is given by the two directions of the adjunction; no
-- completeness of the orders is assumed.
--
-- References: P. Cousot and R. Cousot, "Abstract interpretation: a
-- unified lattice model for static analysis of programs by construction
-- or approximation of fixpoints", POPL 1977, doi:10.1145/512950.512973;
-- B. A. Davey and H. A. Priestley, "Introduction to Lattices and Order",
-- 2nd ed., CUP, 2002, §7.23–7.27 (Galois connections) and §7.1–7.2
-- (closure operators).  Mathlib: `GaloisConnection`
-- (Mathlib/Order/GaloisConnection/Defs.lean).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Order.GaloisConnection where

open import Level using (Level; _⊔_)
open import Relation.Binary.Bundles using (Preorder)
open import Data.Product.Base using (_×_; _,_)

private variable
  c₁ c₂ c₃ ℓ₁ ℓ₂ ℓ₃ e₁ e₂ e₃ : Level

-- The invariant rule needs only a monotone concretisation γ; an
-- abstraction map α need not exist (or be computable), e.g. for
-- predicates on ℕ.
module Concretisation (C : Preorder c₁ e₁ ℓ₁) (A : Preorder c₂ e₂ ℓ₂)
  (let module C = Preorder C) (let module A = Preorder A)
  (γ : A.Carrier → C.Carrier) (γ-mono : ∀ {x y} → x A.≲ y → γ x C.≲ γ y)
  where

  module Abstraction (F : C.Carrier → C.Carrier) (F♯ : A.Carrier → A.Carrier)
    (sound : ∀ a → F (γ a) C.≲ γ (F♯ a)) where

    invariant : ∀ {a} → F♯ a A.≲ a → F (γ a) C.≲ γ a
    invariant F♯a≤a = C.trans (sound _) (γ-mono F♯a≤a)

-- s is a least upper bound of x and y.
record IsJoin (C : Preorder c₁ e₁ ℓ₁) (x y s : Preorder.Carrier C) : Set (c₁ ⊔ ℓ₁) where
  private module C = Preorder C
  field
    left  : x C.≲ s
    right : y C.≲ s
    least : ∀ {z} → x C.≲ z → y C.≲ z → s C.≲ z

record Galois (C : Preorder c₁ e₁ ℓ₁) (A : Preorder c₂ e₂ ℓ₂)
              : Set (c₁ ⊔ c₂ ⊔ ℓ₁ ⊔ ℓ₂ ⊔ e₁ ⊔ e₂) where
  private
    module C = Preorder C
    module A = Preorder A
  field
    α     : C.Carrier → A.Carrier
    γ     : A.Carrier → C.Carrier
    α-cong : ∀ {x y} → x C.≈ y → α x A.≈ α y
    γ-cong : ∀ {x y} → x A.≈ y → γ x C.≈ γ y
    to    : ∀ {c a} → α c A.≲ a → c C.≲ γ a
    from  : ∀ {c a} → c C.≲ γ a → α c A.≲ a

  unit : ∀ c → c C.≲ γ (α c)
  unit c = to A.refl

  counit : ∀ a → α (γ a) A.≲ a
  counit a = from C.refl

  α-mono : ∀ {x y} → x C.≲ y → α x A.≲ α y
  α-mono x≤y = from (C.trans x≤y (unit _))

  γ-mono : ∀ {x y} → x A.≲ y → γ x C.≲ γ y
  γ-mono x≤y = to (A.trans (counit _) x≤y)

  -- α γ α = α and γ α γ = γ, each as two inequalities.
  αγα : ∀ c → α (γ (α c)) A.≲ α c × α c A.≲ α (γ (α c))
  αγα c = counit (α c) , α-mono (unit c)

  γαγ : ∀ a → γ (α (γ a)) C.≲ γ a × γ a C.≲ γ (α (γ a))
  γαγ a = γ-mono (counit a) , unit (γ a)

  ----------------------------------------------------------------------
  -- γ ∘ α is a closure operator

  closure : C.Carrier → C.Carrier
  closure c = γ (α c)

  closure-extensive : ∀ c → c C.≲ closure c
  closure-extensive = unit

  closure-mono : ∀ {x y} → x C.≲ y → closure x C.≲ closure y
  closure-mono x≤y = γ-mono (α-mono x≤y)

  closure-idempotent : ∀ c → closure (closure c) C.≲ closure c
  closure-idempotent c = γ-mono (counit (α c))

  -- If s is a join of x and y, and t a join of closure x and y, then s and t
  -- have the same closure: x may be closed before y is added.
  closure-∨ : ∀ {x y s t} → IsJoin C x y s → IsJoin C (closure x) y t →
    closure s C.≲ closure t × closure t C.≲ closure s
  closure-∨ {x} {y} {s} {t} S T =
    closure-mono (S.least (C.trans (unit x) T.left) T.right) ,
    C.trans (closure-mono (T.least (closure-mono S.left) (C.trans S.right (unit s)))) (closure-idempotent s)
    where
    module S = IsJoin S
    module T = IsJoin T

  ----------------------------------------------------------------------
  -- Abstract interpretation: sound abstract post-fixed points are
  -- concrete invariants.

  module Abstraction (F : C.Carrier → C.Carrier) (F♯ : A.Carrier → A.Carrier)
    (sound : ∀ a → F (γ a) C.≲ γ (F♯ a)) =
    Concretisation.Abstraction C A γ γ-mono F F♯ sound

  -- Soundness stated with α: α (F c) ≤ F♯ (α c) for monotone F♯ gives
  -- the γ-form above.
  sound-from-α : (F : C.Carrier → C.Carrier) (F♯ : A.Carrier → A.Carrier) →
    (∀ {x y} → x A.≲ y → F♯ x A.≲ F♯ y) →
    (∀ c → α (F c) A.≲ F♯ (α c)) →
    ∀ a → F (γ a) C.≲ γ (F♯ a)
  sound-from-α F F♯ F♯-mono αF a = to (A.trans (αF (γ a)) (F♯-mono (counit a)))

------------------------------------------------------------------------
-- Composition

compose : ∀ {C : Preorder c₁ e₁ ℓ₁} {B : Preorder c₂ e₂ ℓ₂}
            {A : Preorder c₃ e₃ ℓ₃} →
          Galois C B → Galois B A → Galois C A
compose G H = record
  { α = λ c → H.α (G.α c)
  ; γ = λ a → G.γ (H.γ a)
  ; α-cong = λ eq → H.α-cong (G.α-cong eq)
  ; γ-cong = λ eq → G.γ-cong (H.γ-cong eq)
  ; to = λ p → G.to (H.to p)
  ; from = λ p → H.from (G.from p) }
  where
  module G = Galois G
  module H = Galois H

identity : ∀ (C : Preorder c₁ e₁ ℓ₁) → Galois C C
identity C = record
  { α = λ c → c ; γ = λ c → c
  ; α-cong = λ eq → eq ; γ-cong = λ eq → eq
  ; to = λ p → p ; from = λ p → p }
