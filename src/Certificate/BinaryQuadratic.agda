------------------------------------------------------------------------
-- Nonnegativity of binary quadratic forms (2 × 2 Gram certificates)
--
-- Completing the square:
--
--   4a · (a x² + b x y + c y²) = (2a x + b y)² + (4ac − b²) y²,
--
-- so if 4ac − b² is nonnegative, then 4a · Q(x, y) is nonnegative for
-- all x, y (`scaled-nonneg`; no sign condition on a is needed).  When
-- 4a is invertible with nonnegative inverse, Q itself is nonnegative.
-- This is
-- one step of an LDLᵀ factorisation of the Gram matrix [[a, b/2],
-- [b/2, c]], stated without division.  The identity holds in every
-- commutative ring (`complete-square`), and the cone is any cone of
-- Certificate.SumOfSquares.
--
-- Reference: completing the square / Lagrange's reduction of quadratic
-- forms; see e.g. G. Strang, "Linear Algebra and Its Applications",
-- 4th ed., §6.1–6.2 (tests for positive definiteness of 2 × 2 matrices).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Certificate.BinaryQuadratic {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; con)
open import Certificate.SumOfSquares R using (Cone)

form : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
form a b c′ x y = a * (x * x) + b * (x * y) + c′ * (y * y)

two four : Carrier
two  = 1# + 1#
four = two * two

complete-square : ∀ a b c′ x y →
  four * a * form a b c′ x y
    ≈ (two * a * x + b * y) * (two * a * x + b * y) + (four * a * c′ - b * b) * (y * y)
complete-square = solve 5 (λ a b c′ x y →
  (two′ :* two′) :* a :* (a :* (x :* x) :+ b :* (x :* y) :+ c′ :* (y :* y))
  := (two′ :* a :* x :+ b :* y) :* (two′ :* a :* x :+ b :* y)
     :+ ((two′ :* two′) :* a :* c′ :- b :* b) :* (y :* y)) refl
  where
  two′ = con (+ 1) :+ con (+ 1)

module _ {p} (K : Cone p) where
  open Cone K

  scaled-nonneg : ∀ {a b c′} → NonNeg (four * a * c′ - b * b) →
                  ∀ x y → NonNeg (four * a * form a b c′ x y)
  scaled-nonneg {a} {b} {c′} disc x y =
    resp (sym (complete-square a b c′ x y))
      (+-closed (square _) (*-closed disc (square y)))
