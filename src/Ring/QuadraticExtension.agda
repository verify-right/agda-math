------------------------------------------------------------------------
-- The quadratic extension R[√d] of a commutative ring R
--
-- Elements are pairs a + b√d with a, b ∈ R, and √d·√d = d.  Conjugation
-- sends a + b√d to a − b√d.  The norm is N(a + b√d) = a² − d·b², and the
-- trace is Tr(a + b√d) = 2a.  This module proves:
--
--   * conj-*      : conjugation is multiplicative;
--   * conj-norm   : x · conj x = N x  (embedded as N x + 0√d);
--   * norm-*      : N(xy) = N(x) N(y)  (Brahmagupta's identity);
--   * unit-from-norm : if N x has an inverse in R, then x is invertible,
--                      with inverse conj x · (N x)⁻¹;
--   * quadraticRing  : R[√d] with componentwise equality is a
--                      commutative ring.
--
-- Special cases include the Gaussian integers ℤ[i] (d = −1) and the rings
-- ℤ[√d] used in Pell's equation.  Reference: K. Ireland and M. Rosen,
-- "A Classical Introduction to Modern Number Theory", 2nd ed., §1.4 and
-- §17.1 (norms in quadratic fields); Mathlib `Zsqrtd.norm_mul`
-- (https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Zsqrtd/Basic.html).
-- Here d is any element of any commutative ring; no field or
-- squarefreeness assumption is needed.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Ring.QuadraticExtension
  {c ℓ} (R : CommutativeRing c ℓ) (d : CommutativeRing.Carrier R) where

open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)
open import Data.Integer.Base using (+_)

open CommutativeRing R
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

-- Elements a + b√d.
infix 5 _+√_
record Q : Set c where
  constructor _+√_
  field
    re im : Carrier
open Q public

infix 4 _≋_
_≋_ : Q → Q → Set ℓ
x ≋ y = (re x ≈ re y) × (im x ≈ im y)

embed : Carrier → Q
embed a = a +√ 0#

infixl 6 _⊕_
infixl 7 _⊗_

_⊕_ : Q → Q → Q
(a +√ b) ⊕ (a′ +√ b′) = (a + a′) +√ (b + b′)

_⊗_ : Q → Q → Q
(a +√ b) ⊗ (a′ +√ b′) = (a * a′ + d * (b * b′)) +√ (a * b′ + b * a′)

conj : Q → Q
conj (a +√ b) = a +√ (- b)

norm : Q → Carrier
norm (a +√ b) = a * a - d * (b * b)

trace : Q → Carrier
trace (a +√ b) = a + a

one : Q
one = embed 1#

------------------------------------------------------------------------
-- Conjugation

conj-involutive : ∀ x → conj (conj x) ≋ x
conj-involutive (a +√ b) = refl , solve 2 (λ D' b → :- (:- b) := b) refl d b

conj-* : ∀ x y → conj (x ⊗ y) ≋ (conj x ⊗ conj y)
conj-* (a +√ b) (a′ +√ b′) =
  solve 5 (λ D' a b a′ b′ → a :* a′ :+ D' :* (b :* b′)
                         := a :* a′ :+ D' :* ((:- b) :* (:- b′))) refl d a b a′ b′ ,
  solve 5 (λ D' a b a′ b′ → :- (a :* b′ :+ b :* a′)
                         := a :* (:- b′) :+ (:- b) :* a′) refl d a b a′ b′

-- x · conj x = N x, embedded in R[√d].
conj-norm : ∀ x → (x ⊗ conj x) ≋ embed (norm x)
conj-norm (a +√ b) =
  solve 3 (λ D' a b → a :* a :+ D' :* (b :* (:- b))
                   := a :* a :- D' :* (b :* b)) refl d a b ,
  solve 3 (λ D' a b → a :* (:- b) :+ b :* a := con (+ 0)) refl d a b

conj-trace : ∀ x → re (x ⊕ conj x) ≈ trace x
conj-trace (a +√ b) = refl

------------------------------------------------------------------------
-- The norm is multiplicative (Brahmagupta's identity)

norm-* : ∀ x y → norm (x ⊗ y) ≈ norm x * norm y
norm-* (a +√ b) (a′ +√ b′) =
  solve 5 (λ D' a b a′ b′ →
      (a :* a′ :+ D' :* (b :* b′)) :* (a :* a′ :+ D' :* (b :* b′))
        :- D' :* ((a :* b′ :+ b :* a′) :* (a :* b′ :+ b :* a′))
    := (a :* a :- D' :* (b :* b)) :* (a′ :* a′ :- D' :* (b′ :* b′)))
    refl d a b a′ b′

norm-conj : ∀ x → norm (conj x) ≈ norm x
norm-conj (a +√ b) =
  solve 3 (λ D' a b → a :* a :- D' :* ((:- b) :* (:- b))
                   := a :* a :- D' :* (b :* b)) refl d a b

norm-cong : ∀ {x y} → x ≋ y → norm x ≈ norm y
norm-cong (p , q) = +-cong (*-cong p p) (-‿cong (*-cong refl (*-cong q q)))

------------------------------------------------------------------------
-- Units
--
-- If n · N x = 1 then conj x · n inverts x.  Conversely, if x y = 1 then
-- N x · N y = N 1 = 1 by norm-*, so the norm of a unit is a unit.

unit-from-norm : ∀ x n → n * norm x ≈ 1# →
                 (x ⊗ (conj x ⊗ embed n)) ≋ one
unit-from-norm (a +√ b) n inv =
  (begin
     a * (a * n + d * (- b * 0#)) + d * (b * (a * 0# + - b * n))
       ≈⟨ solve 4 (λ D' a b n →
             a :* (a :* n :+ D' :* ((:- b) :* con (+ 0)))
               :+ D' :* (b :* (a :* con (+ 0) :+ (:- b) :* n))
           := n :* (a :* a :- D' :* (b :* b))) refl d a b n ⟩
     n * (a * a - d * (b * b))
       ≈⟨ inv ⟩
     1# ∎) ,
  solve 4 (λ D' a b n →
      a :* (a :* con (+ 0) :+ (:- b) :* n) :+ b :* (a :* n :+ D' :* ((:- b) :* con (+ 0)))
    := con (+ 0)) refl d a b n

norm-of-unit : ∀ x y → (x ⊗ y) ≋ one → norm x * norm y ≈ 1#
norm-of-unit x y xy=1 = begin
  norm x * norm y  ≈⟨ sym (norm-* x y) ⟩
  norm (x ⊗ y)     ≈⟨ norm-cong xy=1 ⟩
  norm one         ≈⟨ solve 1 (λ D' → con (+ 1) :* con (+ 1) :- D' :* (con (+ 0) :* con (+ 0)) := con (+ 1)) refl d ⟩
  1#               ∎

------------------------------------------------------------------------
-- R[√d] is a commutative ring
--
-- Every law holds componentwise as a polynomial identity in R, checked
-- by the integer-coefficient ring solver.

infix 8 ⊖_
⊖_ : Q → Q
⊖ (a +√ b) = (- a) +√ (- b)

zeroQ : Q
zeroQ = embed 0#

open import Algebra.Structures _≋_
  using (IsEquivalence; IsMagma; IsSemigroup; IsMonoid; IsGroup;
         IsAbelianGroup; IsRing; IsCommutativeRing)
import Relation.Binary.Structures as RS

private
  ≋-isEquivalence : RS.IsEquivalence _≋_
  ≋-isEquivalence = record
    { refl  = refl , refl
    ; sym   = λ (p , q) → sym p , sym q
    ; trans = λ (p , q) (p′ , q′) → trans p p′ , trans q q′ }

  ⊕-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊕ u) ≋ (y ⊕ v)
  ⊕-cong (p , q) (p′ , q′) = +-cong p p′ , +-cong q q′

  ⊗-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊗ u) ≋ (y ⊗ v)
  ⊗-cong (p , q) (p′ , q′) =
    +-cong (*-cong p p′) (*-cong refl (*-cong q q′)) ,
    +-cong (*-cong p q′) (*-cong q p′)

  ⊖-cong : ∀ {x y} → x ≋ y → (⊖ x) ≋ (⊖ y)
  ⊖-cong (p , q) = -‿cong p , -‿cong q

  ⊕-assoc : ∀ x y z → ((x ⊕ y) ⊕ z) ≋ (x ⊕ (y ⊕ z))
  ⊕-assoc (a +√ b) (a′ +√ b′) (a″ +√ b″) = +-assoc a a′ a″ , +-assoc b b′ b″

  ⊕-comm : ∀ x y → (x ⊕ y) ≋ (y ⊕ x)
  ⊕-comm (a +√ b) (a′ +√ b′) = +-comm a a′ , +-comm b b′

  ⊕-identityˡ : ∀ x → (zeroQ ⊕ x) ≋ x
  ⊕-identityˡ (a +√ b) = +-identityˡ a , +-identityˡ b

  ⊕-identityʳ : ∀ x → (x ⊕ zeroQ) ≋ x
  ⊕-identityʳ (a +√ b) = +-identityʳ a , +-identityʳ b

  ⊖-inverseˡ : ∀ x → ((⊖ x) ⊕ x) ≋ zeroQ
  ⊖-inverseˡ (a +√ b) = -‿inverseˡ a , -‿inverseˡ b

  ⊖-inverseʳ : ∀ x → (x ⊕ (⊖ x)) ≋ zeroQ
  ⊖-inverseʳ (a +√ b) = -‿inverseʳ a , -‿inverseʳ b

  ⊗-assoc : ∀ x y z → ((x ⊗ y) ⊗ z) ≋ (x ⊗ (y ⊗ z))
  ⊗-assoc (a +√ b) (a′ +√ b′) (a″ +√ b″) =
    solve 7 (λ D' a b a′ b′ a″ b″ →
        (a :* a′ :+ D' :* (b :* b′)) :* a″ :+ D' :* ((a :* b′ :+ b :* a′) :* b″)
      := a :* (a′ :* a″ :+ D' :* (b′ :* b″)) :+ D' :* (b :* (a′ :* b″ :+ b′ :* a″)))
      refl d a b a′ b′ a″ b″ ,
    solve 7 (λ D' a b a′ b′ a″ b″ →
        (a :* a′ :+ D' :* (b :* b′)) :* b″ :+ (a :* b′ :+ b :* a′) :* a″
      := a :* (a′ :* b″ :+ b′ :* a″) :+ b :* (a′ :* a″ :+ D' :* (b′ :* b″)))
      refl d a b a′ b′ a″ b″

  ⊗-comm : ∀ x y → (x ⊗ y) ≋ (y ⊗ x)
  ⊗-comm (a +√ b) (a′ +√ b′) =
    solve 5 (λ D' a b a′ b′ → a :* a′ :+ D' :* (b :* b′)
                            := a′ :* a :+ D' :* (b′ :* b)) refl d a b a′ b′ ,
    solve 5 (λ D' a b a′ b′ → a :* b′ :+ b :* a′
                            := a′ :* b :+ b′ :* a) refl d a b a′ b′

  ⊗-identityˡ : ∀ x → (one ⊗ x) ≋ x
  ⊗-identityˡ (a +√ b) =
    solve 3 (λ D' a b → con (+ 1) :* a :+ D' :* (con (+ 0) :* b) := a) refl d a b ,
    solve 3 (λ D' a b → con (+ 1) :* b :+ con (+ 0) :* a := b) refl d a b

  ⊗-identityʳ : ∀ x → (x ⊗ one) ≋ x
  ⊗-identityʳ x = ≋-trans (⊗-comm x one) (⊗-identityˡ x)
    where open RS.IsEquivalence ≋-isEquivalence renaming (trans to ≋-trans)

  ⊗-distribˡ : ∀ x y z → (x ⊗ (y ⊕ z)) ≋ ((x ⊗ y) ⊕ (x ⊗ z))
  ⊗-distribˡ (a +√ b) (a′ +√ b′) (a″ +√ b″) =
    solve 7 (λ D' a b a′ b′ a″ b″ →
        a :* (a′ :+ a″) :+ D' :* (b :* (b′ :+ b″))
      := (a :* a′ :+ D' :* (b :* b′)) :+ (a :* a″ :+ D' :* (b :* b″)))
      refl d a b a′ b′ a″ b″ ,
    solve 7 (λ D' a b a′ b′ a″ b″ →
        a :* (b′ :+ b″) :+ b :* (a′ :+ a″)
      := (a :* b′ :+ b :* a′) :+ (a :* b″ :+ b :* a″))
      refl d a b a′ b′ a″ b″

  ⊗-distribʳ : ∀ x y z → ((y ⊕ z) ⊗ x) ≋ ((y ⊗ x) ⊕ (z ⊗ x))
  ⊗-distribʳ x y z = ≋-trans (⊗-comm (y ⊕ z) x)
    (≋-trans (⊗-distribˡ x y z) (⊕-cong (⊗-comm x y) (⊗-comm x z)))
    where open RS.IsEquivalence ≋-isEquivalence renaming (trans to ≋-trans)

quadratic-isCommutativeRing : IsCommutativeRing _⊕_ _⊗_ ⊖_ zeroQ one
quadratic-isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = ≋-isEquivalence ; ∙-cong = ⊕-cong }
            ; assoc = ⊕-assoc }
          ; identity = ⊕-identityˡ , ⊕-identityʳ }
        ; inverse = ⊖-inverseˡ , ⊖-inverseʳ
        ; ⁻¹-cong = ⊖-cong }
      ; comm = ⊕-comm }
    ; *-cong = ⊗-cong
    ; *-assoc = ⊗-assoc
    ; *-identity = ⊗-identityˡ , ⊗-identityʳ
    ; distrib = ⊗-distribˡ , ⊗-distribʳ }
  ; *-comm = ⊗-comm }

quadraticRing : CommutativeRing c ℓ
quadraticRing = record { isCommutativeRing = quadratic-isCommutativeRing }
