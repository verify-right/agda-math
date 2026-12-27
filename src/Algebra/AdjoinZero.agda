{-# OPTIONS --safe --without-K #-}
-- Adding a zero to a semiring without zero.
--
-- Let _+_ be associative and commutative, let (_*_, 1#) be a monoid, and let
-- _*_ distribute over _+_. A new element ∙ with ∙ + x = x and ∙ * x = ∙ makes
-- a semiring (`semiring`). For min and + on ℕ the new element is ∞.
-- The additive laws are those of Algebra.Construct.Add.Identity (standard library).
open import Algebra.Core using (Op₂)
open import Algebra.Definitions using (Commutative; _DistributesOver_)
open import Algebra.Structures using (IsSemigroup; IsMonoid)
open import Relation.Binary.Core using (Rel)

module Algebra.AdjoinZero {a ℓ} {A : Set a} {_≈_ : Rel A ℓ} {_+_ _*_ : Op₂ A} {1# : A}
  (+-isSemigroup : IsSemigroup _≈_ _+_) (+-comm : Commutative _≈_ _+_)
  (*-isMonoid : IsMonoid _≈_ _*_ 1#) (distrib : _DistributesOver_ _≈_ _*_ _+_) where

open import Algebra.Bundles using (Semiring)
open import Algebra.Construct.Add.Identity using (liftOp; isMonoid)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (_⊔_)
open import Relation.Binary.Construct.Add.Point.Equality _≈_ public using (_≈∙_; ∙≈∙; [_]; [≈]-injective; ≈∙-refl)
open import Relation.Nullary.Construct.Add.Point public using (Pointed; ∙; [_])

private module M = IsMonoid *-isMonoid

infixl 6 _⊕_
_⊕_ : Op₂ (Pointed A)
_⊕_ = liftOp _+_

infixl 7 _⊛_
_⊛_ : Op₂ (Pointed A)
[ x ] ⊛ [ y ] = [ x * y ]
[ _ ] ⊛ ∙     = ∙
∙     ⊛ _     = ∙

private
  same : ∀ {x} → x ≈∙ x
  same = ≈∙-refl M.refl

  ⊕-comm : ∀ x y → (x ⊕ y) ≈∙ (y ⊕ x)
  ⊕-comm [ x ] [ y ] = [ +-comm x y ]
  ⊕-comm [ x ] ∙     = same
  ⊕-comm ∙     [ y ] = same
  ⊕-comm ∙     ∙     = same

  ⊛-cong : ∀ {x x′ y y′} → x ≈∙ x′ → y ≈∙ y′ → (x ⊛ y) ≈∙ (x′ ⊛ y′)
  ⊛-cong [ e ] [ f ] = [ M.∙-cong e f ]
  ⊛-cong [ _ ] ∙≈∙   = ∙≈∙
  ⊛-cong ∙≈∙   _     = ∙≈∙

  ⊛-assoc : ∀ x y z → ((x ⊛ y) ⊛ z) ≈∙ (x ⊛ (y ⊛ z))
  ⊛-assoc [ x ] [ y ] [ z ] = [ M.assoc x y z ]
  ⊛-assoc [ _ ] [ _ ] ∙     = ∙≈∙
  ⊛-assoc [ _ ] ∙     _     = ∙≈∙
  ⊛-assoc ∙     _     _     = ∙≈∙

  ⊛-identityˡ : ∀ x → ([ 1# ] ⊛ x) ≈∙ x
  ⊛-identityˡ [ x ] = [ M.identityˡ x ]
  ⊛-identityˡ ∙     = ∙≈∙

  ⊛-identityʳ : ∀ x → (x ⊛ [ 1# ]) ≈∙ x
  ⊛-identityʳ [ x ] = [ M.identityʳ x ]
  ⊛-identityʳ ∙     = ∙≈∙

  ⊛-zeroʳ : ∀ x → (x ⊛ ∙) ≈∙ ∙
  ⊛-zeroʳ [ _ ] = ∙≈∙
  ⊛-zeroʳ ∙     = ∙≈∙

  ⊛-distribˡ : ∀ x y z → (x ⊛ (y ⊕ z)) ≈∙ (x ⊛ y ⊕ x ⊛ z)
  ⊛-distribˡ [ x ] [ y ] [ z ] = [ proj₁ distrib x y z ]
  ⊛-distribˡ [ _ ] [ _ ] ∙     = same
  ⊛-distribˡ [ _ ] ∙     [ _ ] = same
  ⊛-distribˡ [ _ ] ∙     ∙     = same
  ⊛-distribˡ ∙     _     _     = same

  ⊛-distribʳ : ∀ x y z → ((y ⊕ z) ⊛ x) ≈∙ (y ⊛ x ⊕ z ⊛ x)
  ⊛-distribʳ [ x ] [ y ] [ z ] = [ proj₂ distrib x y z ]
  ⊛-distribʳ ∙     [ _ ] [ _ ] = same
  ⊛-distribʳ [ _ ] [ _ ] ∙     = same
  ⊛-distribʳ ∙     [ _ ] ∙     = same
  ⊛-distribʳ [ _ ] ∙     [ _ ] = same
  ⊛-distribʳ ∙     ∙     [ _ ] = same
  ⊛-distribʳ _     ∙     ∙     = same

semiring : Semiring a (a ⊔ ℓ)
semiring = record
  { Carrier = Pointed A ; _≈_ = _≈∙_ ; _+_ = _⊕_ ; _*_ = _⊛_ ; 0# = ∙ ; 1# = [ 1# ]
  ; isSemiring = record
    { isSemiringWithoutAnnihilatingZero = record
      { +-isCommutativeMonoid = record { isMonoid = isMonoid +-isSemigroup ; comm = ⊕-comm }
      ; *-cong = ⊛-cong
      ; *-assoc = ⊛-assoc
      ; *-identity = ⊛-identityˡ , ⊛-identityʳ
      ; distrib = ⊛-distribˡ , ⊛-distribʳ }
    ; zero = (λ _ → ∙≈∙) , ⊛-zeroʳ } }
