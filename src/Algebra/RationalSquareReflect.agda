{-# OPTIONS --safe --without-K #-}
-- For rationals x, y ≥ 0, x² ≤ y² implies x ≤ y: otherwise y < x, and
-- y·y ≤ x·y < x·x.
module Algebra.RationalSquareReflect where

open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_; positive; nonNegative)
import Data.Rational.Properties as QP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)

reflect : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → x * x ≤ y * y → x ≤ y
reflect {x} {y} 0≤x 0≤y sq with x QP.≤? y
... | yes x≤y = x≤y
... | no x≰y = ⊥-elim (QP.≤⇒≯ sq (QP.≤-<-trans
      (QP.*-monoʳ-≤-nonNeg y {{nonNegative 0≤y}} (QP.<⇒≤ y<x))
      (QP.*-monoʳ-<-pos x {{positive (QP.≤-<-trans 0≤y y<x)}} y<x)))
  where y<x = QP.≰⇒> x≰y
