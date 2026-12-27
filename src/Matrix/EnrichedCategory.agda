{-# OPTIONS --safe --without-K #-}
-- Categories enriched in an idempotent semiring, as matrices.
--
-- Order an idempotent semiring by x ⊑ y when x + y = y. A category enriched in
-- it, with objects Fin n, is a matrix C of hom-objects with
--   1 ⊑ C(i, i)   and   C(i, k) · C(k, j) ⊑ C(i, j)          (`IsEnriched`).
-- Over Bool this is a preorder. Over (min, +) with ∞ it is a distance with
-- d(i, i) = 0 and the triangle inequality: ⊑ is then ≥ on numbers.
--   idempotent      a category satisfies C · C = C;
--   power-least     every power of A lies below every category above A;
--   free            if A has identities and Aᵏ⁺¹ ⊑ Aᵏ, then Aᵏ is a category
--                   above A, the least one: the free enriched category on A.
--   IsFree, unique  the universal property, which determines the category.
-- Matrix.ShortWalks proves Aᵏ⁺¹ ⊑ Aᵏ for k + 1 vertices when 1 is the greatest
-- element; Matrix.Closure then computes the free category directly.
-- Reference: F. W. Lawvere, Metric spaces, generalized logic, and closed
--   categories, 1973, https://doi.org/10.1007/BF02924844
open import Algebra.Bundles using (IdempotentSemiring)
module Matrix.EnrichedCategory {c ℓ} (R : IdempotentSemiring c ℓ) where

open IdempotentSemiring R hiding (zero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Level using (_⊔_)
open import Matrix.Walks semiring public
open import Relation.Binary.Reasoning.Setoid setoid

infix 4 _⊑_ _⊑ᴹ_
_⊑_ : Carrier → Carrier → Set ℓ
x ⊑ y = x + y ≈ y

⊑-reflexive : ∀ {x y} → x ≈ y → x ⊑ y
⊑-reflexive e = trans (+-congʳ e) (+-idem _)

⊑-refl : ∀ {x} → x ⊑ x
⊑-refl = +-idem _

⊑-trans : ∀ {x y z} → x ⊑ y → y ⊑ z → x ⊑ z
⊑-trans {x} {y} {z} e f = begin
  x + z        ≈⟨ +-congˡ f ⟨
  x + (y + z)  ≈⟨ +-assoc x y z ⟨
  x + y + z    ≈⟨ +-congʳ e ⟩
  y + z        ≈⟨ f ⟩
  z            ∎

⊑-antisym : ∀ {x y} → x ⊑ y → y ⊑ x → x ≈ y
⊑-antisym e f = trans (sym f) (trans (+-comm _ _) e)

-- 1 is the greatest element.
Bounded : Set (c ⊔ ℓ)
Bounded = ∀ x → x ⊑ 1#

0-least : ∀ x → 0# ⊑ x
0-least = +-identityˡ

-- x + y is the least upper bound.
+-upperˡ : ∀ x y → x ⊑ x + y
+-upperˡ x y = trans (sym (+-assoc x x y)) (+-congʳ (+-idem x))

+-upperʳ : ∀ x y → y ⊑ x + y
+-upperʳ x y = ⊑-trans (+-upperˡ y x) (⊑-reflexive (+-comm y x))

+-least : ∀ {x y z} → x ⊑ z → y ⊑ z → x + y ⊑ z
+-least {x} {y} {z} e f = trans (+-assoc x y z) (trans (+-congˡ f) e)

*-mono : ∀ {x x′ y y′} → x ⊑ x′ → y ⊑ y′ → x * y ⊑ x′ * y′
*-mono {x} {x′} {y} {y′} e f = ⊑-trans
  (trans (sym (distribˡ x y y′)) (*-congˡ f))
  (trans (sym (distribʳ y′ x x′)) (*-congʳ e))

-- A finite sum is the least upper bound of its terms.
sum-upper : ∀ {n} (f : Fin n → Carrier) i → f i ⊑ sum f
sum-upper f zero = +-upperˡ _ _
sum-upper f (suc i) = ⊑-trans (sum-upper (λ k → f (suc k)) i) (+-upperʳ _ _)

sum-least : ∀ {n} (f : Fin n → Carrier) {z} → (∀ i → f i ⊑ z) → sum f ⊑ z
sum-least {zero} f h = 0-least _
sum-least {suc n} f h = +-least (h zero) (sum-least (λ k → f (suc k)) (λ k → h (suc k)))

------------------------------------------------------------------------
-- Matrices, ordered entrywise

_⊑ᴹ_ : ∀ {m n} → Matrix m n → Matrix m n → Set ℓ
A ⊑ᴹ B = ∀ i j → A i j ⊑ B i j

·-mono : ∀ {m k n} {A A′ : Matrix m k} {B B′ : Matrix k n} → A ⊑ᴹ A′ → B ⊑ᴹ B′ → A · B ⊑ᴹ A′ · B′
·-mono {A′ = A′} {B′ = B′} e f i j = sum-least _ (λ l → ⊑-trans (*-mono (e i l) (f l j)) (sum-upper (λ l → A′ i l * B′ l j) l))

-- The identity matrix.
I-diagonal : ∀ {n} (i : Fin n) → I i i ≈ 1#
I-diagonal zero = refl
I-diagonal (suc i) = I-diagonal i

I-least : ∀ {n} (D : Matrix n n) → (∀ i → 1# ⊑ D i i) → I ⊑ᴹ D
I-least D h zero zero = h zero
I-least D h zero (suc j) = 0-least _
I-least D h (suc i) zero = 0-least _
I-least D h (suc i) (suc j) = I-least (λ p q → D (suc p) (suc q)) (λ p → h (suc p)) i j

record IsEnriched {n} (C : Matrix n n) : Set (c ⊔ ℓ) where
  field
    identity : ∀ i → 1# ⊑ C i i
    compose  : ∀ i k j → C i k * C k j ⊑ C i j

  I⊑ : I ⊑ᴹ C
  I⊑ = I-least C identity

  ·⊑ : C · C ⊑ᴹ C
  ·⊑ i j = sum-least _ (λ k → compose i k j)

  idempotent : C · C ≋ C
  idempotent i j = ⊑-antisym (·⊑ i j)
    (⊑-trans (⊑-reflexive (sym (·-identityʳ C i j))) (·-mono {A = C} {C} {I} {C} (λ _ _ → ⊑-refl) I⊑ i j))

open IsEnriched

-- One more step along A changes nothing, if A has identities.
absorbs : ∀ {n} {A C : Matrix n n} → (∀ i → 1# ⊑ A i i) → IsEnriched C → A ⊑ᴹ C → C · A ≋ C
absorbs {A = A} {C} loops cat e i j = ⊑-antisym
  (⊑-trans (·-mono {A = C} {C} {A} {C} (λ _ _ → ⊑-refl) e i j) (·⊑ cat i j))
  (⊑-trans (⊑-reflexive (sym (·-identityʳ C i j))) (·-mono {A = C} {C} {I} {A} (λ _ _ → ⊑-refl) (I-least A loops) i j))

-- C is the free enriched category on A: the least one above A.
record IsFree {n} (A C : Matrix n n) : Set (c ⊔ ℓ) where
  field
    enriched : IsEnriched C
    unit     : A ⊑ᴹ C
    least    : ∀ {D} → IsEnriched D → A ⊑ᴹ D → C ⊑ᴹ D

-- Being free is invariant under equality of matrices.
IsFree-≋ : ∀ {n} {A C D : Matrix n n} → C ≋ D → IsFree A C → IsFree A D
IsFree-≋ {C = C} {D} e p = record
  { enriched = record
    { identity = λ i → ⊑-trans (identity enriched i) (to i i)
    ; compose = λ i k j → ⊑-trans (*-mono (from i k) (from k j)) (⊑-trans (compose enriched i k j) (to i j)) }
  ; unit = λ i j → ⊑-trans (unit i j) (to i j)
  ; least = λ cat f i j → ⊑-trans (from i j) (least cat f i j) }
  where
  open IsFree p
  to : C ⊑ᴹ D
  to i j = ⊑-reflexive (e i j)
  from : D ⊑ᴹ C
  from i j = ⊑-reflexive (sym (e i j))

unique : ∀ {n} {A C D : Matrix n n} → IsFree A C → IsFree A D → C ≋ D
unique p q i j = ⊑-antisym (IsFree.least p (IsFree.enriched q) (IsFree.unit q) i j) (IsFree.least q (IsFree.enriched p) (IsFree.unit p) i j)

power-least : ∀ {n} {A C : Matrix n n} → IsEnriched C → A ⊑ᴹ C → ∀ k → A ^ k ⊑ᴹ C
power-least cat e zero = I⊑ cat
power-least {A = A} cat e (suc k) i j = ⊑-trans (·-mono {A = A} {B = A ^ k} e (power-least cat e k) i j) (·⊑ cat i j)

module _ {n} (A : Matrix n n) (loops : ∀ i → 1# ⊑ A i i) (k : ℕ) (stable : A ^ suc k ⊑ᴹ A ^ k) where
  private
    -- A⁰ = I has 1 on its diagonal, and Aᵐ⁺¹(i, i) contains A(i, i) · Aᵐ(i, i).
    power-loops : ∀ m i → 1# ⊑ (A ^ m) i i
    power-loops zero i = ⊑-reflexive (sym (I-diagonal i))
    power-loops (suc m) i = ⊑-trans (⊑-reflexive (sym (*-identityˡ 1#)))
      (⊑-trans (*-mono (loops i) (power-loops m i)) (sum-upper (λ l → A i l * (A ^ m) l i) i))

    absorb : ∀ m → A ^ m · A ^ k ⊑ᴹ A ^ k
    absorb zero i j = ⊑-reflexive (·-identityˡ (A ^ k) i j)
    absorb (suc m) i j = ⊑-trans (⊑-reflexive (·-assoc A (A ^ m) (A ^ k) i j))
      (⊑-trans (·-mono {A = A} (λ _ _ → ⊑-refl) (absorb m) i j) (stable i j))

  free : IsEnriched (A ^ k)
  free = record
    { identity = power-loops k
    ; compose = λ i l j → ⊑-trans (sum-upper (λ l → (A ^ k) i l * (A ^ k) l j) l) (absorb k i j) }

  -- The generators lie below their free category.
  generators : A ⊑ᴹ A ^ k
  generators i j = ⊑-trans (⊑-reflexive (sym (·-identityʳ A i j)))
    (⊑-trans (·-mono {A = A} (λ _ _ → ⊑-refl) (I⊑ free) i j) (stable i j))

  power-isFree : IsFree A (A ^ k)
  power-isFree = record { enriched = free ; unit = generators ; least = λ cat e → power-least cat e k }
