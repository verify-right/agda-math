{-# OPTIONS --safe --without-K #-}
-- The embedding ℤ → ℚ, z ↦ z/1, is an injective ring homomorphism that
-- reflects the order.
--
-- stdlib normalizes rationals, so z/1 does not compute to a fixed form for
-- variable z. The proofs therefore go through the unnormalized rationals:
-- toℚᵘ (z/1) ≃ z/1 in ℚᵘ (`toℚᵘ-fromℚᵘ`), where the laws hold by integer
-- arithmetic, and `toℚᵘ` is injective and reflects ≤.
module Algebra.IntegerRational where

open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as ℚ using (ℚ; toℚᵘ; fromℚᵘ)
import Data.Rational.Properties as QP
open import Data.Rational.Unnormalised.Base as ℚᵘ using (ℚᵘ; mkℚᵘ; *≡*; *≤*)
import Data.Rational.Unnormalised.Properties as UP
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

ι : ℤ → ℚ
ι z = fromℚᵘ (mkℚᵘ z 0)

private
  -- toℚᵘ (ι z) ≃ z/1.
  unfold : ∀ z → toℚᵘ (ι z) ℚᵘ.≃ mkℚᵘ z 0
  unfold z = QP.toℚᵘ-fromℚᵘ (mkℚᵘ z 0)

  fold : ∀ {p z} → toℚᵘ p ℚᵘ.≃ mkℚᵘ z 0 → p ≡ ι z
  fold {p} {z} e = QP.toℚᵘ-injective (UP.≃-trans e (UP.≃-sym (unfold z)))

  by-int : ∀ {x y} → x ℤ.* ℤ.+ 1 ≡ y ℤ.* ℤ.+ 1 → mkℚᵘ x 0 ℚᵘ.≃ mkℚᵘ y 0
  by-int e = *≡* e

  one : ∀ x → x ℤ.* ℤ.+ 1 ≡ x
  one = ℤP.*-identityʳ

+-homo : ∀ x y → ι (x ℤ.+ y) ≡ ι x ℚ.+ ι y
+-homo x y = sym (fold {z = x ℤ.+ y} (UP.≃-trans (QP.toℚᵘ-homo-+ (ι x) (ι y))
  (UP.≃-trans (UP.+-cong (unfold x) (unfold y))
    (by-int (trans (one _) (trans (cong₂ ℤ._+_ (one x) (one y)) (sym (one _))))))))
  where open import Relation.Binary.PropositionalEquality using (cong₂)

*-homo : ∀ x y → ι (x ℤ.* y) ≡ ι x ℚ.* ι y
*-homo x y = sym (fold {z = x ℤ.* y} (UP.≃-trans (QP.toℚᵘ-homo-* (ι x) (ι y))
  (UP.≃-trans (UP.*-cong (unfold x) (unfold y)) UP.≃-refl)))

-‿homo : ∀ x → ι (ℤ.- x) ≡ ℚ.- ι x
-‿homo x = sym (fold {z = ℤ.- x} (UP.≃-trans (QP.toℚᵘ-homo‿- (ι x)) (UP.-‿cong (unfold x))))

isRingHomomorphism : IsRingHomomorphism (CommutativeRing.rawRing ℤP.+-*-commutativeRing) (CommutativeRing.rawRing QP.+-*-commutativeRing) ι
isRingHomomorphism = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = cong ι } ; homo = +-homo }
        ; ε-homo = refl }
      ; *-homo = *-homo }
    ; 1#-homo = refl }
  ; -‿homo = -‿homo }

-- ι reflects ≤.
reflect-≤ : ∀ {x y} → ι x ℚ.≤ ι y → x ℤ.≤ y
reflect-≤ {x} {y} h with UP.≤-respʳ-≃ (unfold y) (UP.≤-respˡ-≃ (unfold x) (QP.toℚᵘ-mono-≤ h))
... | *≤* le = subst₂ ℤ._≤_ (one x) (one y) le
  where open import Relation.Binary.PropositionalEquality using (subst₂)

------------------------------------------------------------------------
-- ℤ as an ordered ring

open import Data.Integer.Base using (_≤_; 0ℤ; nonNegative)
open import Probability.Order (CommutativeRing.commutativeSemiring ℤP.+-*-commutativeRing) using (Ordered)
open import Level using (0ℓ)

ordered : Ordered 0ℓ
ordered = record
  { _≤_ = _≤_
  ; ≤-reflexive = ℤP.≤-reflexive
  ; ≤-trans = ℤP.≤-trans
  ; +-mono = ℤP.+-mono-≤
  ; *-mono-nonneg = λ {w} 0≤w x≤y → ℤP.*-monoˡ-≤-nonNeg w {{nonNegative 0≤w}} x≤y
  ; 0≤1 = ℤP.nonNegative⁻¹ (ℤ.+ 1)
  }

-- Squares are nonnegative: reflect the statement from ℚ.
square-nonneg : ∀ x → 0ℤ ≤ x ℤ.* x
square-nonneg x = reflect-≤ (subst (ℚ._≤_ ℚ.0ℚ) (sym (*-homo x x)) (Algebra.RationalOrder.square-nonneg (ι x)))
  where
  open import Relation.Binary.PropositionalEquality using (subst)
  import Algebra.RationalOrder
