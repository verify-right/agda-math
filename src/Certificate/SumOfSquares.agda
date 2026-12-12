------------------------------------------------------------------------
-- Sum-of-squares certificates for polynomial nonnegativity
--
-- Let R be a commutative ring with a set of "nonnegative" elements that
-- respects ≈, is closed under + and ·, and contains every square (a
-- preorder cone, e.g. 0 ≤ x in ℚ or ℝ).  A certificate is a list of
-- pairs (cᵢ, qᵢ) with cᵢ nonnegative and qᵢ a polynomial; it denotes
--
--   s = Σ cᵢ · qᵢ²,
--
-- computed in agda-polynomial-algebra's dense representation.  Then
-- s(x) is nonnegative for every x (`sos-nonneg`), so any p with the
-- same coefficients as s is nonnegative everywhere (`certified`).
-- Checking a certificate is polynomial arithmetic plus a coefficient
-- comparison; no search or real-number reasoning is needed.
--
-- Reference: P. A. Parrilo, "Semidefinite programming relaxations for
-- semialgebraic problems", Mathematical Programming 96, 2003,
-- doi:10.1007/s10107-003-0387-5, §3 (SOS decompositions as certificates
-- of nonnegativity).  Hilbert (1888) showed that not every nonnegative
-- polynomial in several variables is a sum of squares; in one variable
-- over ℝ every nonnegative polynomial is.  Only soundness is proved here.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)
open import Level using (Level; _⊔_; suc)

module Certificate.SumOfSquares {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Polynomial.Dense R using (Poly; con; eval; plusP; scale)
open import Polynomial.DenseLaws R using (plus-eval; scale-eval; mul-eval)
open import Polynomial.Dense R using (mulP)

record Cone p : Set (c ⊔ ℓ ⊔ suc p) where
  field
    NonNeg   : Carrier → Set p
    resp     : ∀ {x y} → x ≈ y → NonNeg x → NonNeg y
    +-closed : ∀ {x y} → NonNeg x → NonNeg y → NonNeg (x + y)
    *-closed : ∀ {x y} → NonNeg x → NonNeg y → NonNeg (x * y)
    square   : ∀ x → NonNeg (x * x)
    zero-nonneg : NonNeg 0#

module _ {p} (K : Cone p) where
  open Cone K

  Term : Set c
  Term = Carrier × Σ ℕ Poly

  Certificate : Set c
  Certificate = List Term

  Valid : Certificate → Set (c ⊔ p)
  Valid = All (λ t → NonNeg (proj₁ t))

  -- The polynomial Σ cᵢ qᵢ².
  sos : Certificate → Σ ℕ Poly
  sos []                    = _ , con 0#
  sos ((cᵢ , _ , q) ∷ rest) = _ , plusP (scale cᵢ (mulP q q)) (proj₂ (sos rest))

  sos-nonneg : ∀ cert → Valid cert → ∀ x → NonNeg (eval (proj₂ (sos cert)) x)
  sos-nonneg []                    []          x = zero-nonneg
  sos-nonneg ((cᵢ , _ , q) ∷ rest) (cᵢ≥0 ∷ ok) x =
    resp (sym (trans (plus-eval (scale cᵢ (mulP q q)) (proj₂ (sos rest)) x)
                (+-cong (trans (scale-eval cᵢ (mulP q q) x) (*-cong refl (mul-eval q q x))) refl)))
      (+-closed (*-closed cᵢ≥0 (square (eval q x))) (sos-nonneg rest ok x))

  -- A polynomial equal to a valid certificate's polynomial is nonnegative.
  certified : ∀ cert → Valid cert → ∀ (p : Poly (proj₁ (sos cert))) →
              p ≡ proj₂ (sos cert) →
              ∀ x → NonNeg (eval p x)
  certified cert ok p ≡.refl = sos-nonneg cert ok
