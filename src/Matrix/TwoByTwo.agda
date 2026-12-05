{-# OPTIONS --safe --without-K #-}
-- Trace and determinant identities for 2 × 2 matrices over a commutative ring.
--
--   * `cayley-hamilton`: A² − tr(A)·A + det(A)·I = 0.
--   * `trace-square`: tr(A)² − tr(A²) = det(A) + det(A) (no division by 2).
--   * `det-mul`: det(AB) = det(A)·det(B).
--   * `trace-cyclic`: tr(AB) = tr(BA).
--   * `rank-two`: tr A·tr B·tr C − tr A·tr(BC) − tr B·tr(CA) − tr C·tr(AB)
--       + tr(ABC) + tr(ACB) = 0, the polarization of Cayley–Hamilton in
--       three variables (eval:sweeps of the family-381 sweep preprint,
--       github.com/openai/math, "Gluing sweep operators and skein width in
--       dimension four", Dec. 2026; classically Procesi, "The invariant
--       theory of n × n matrices", Adv. Math. 19 (1976), trace identities).
-- All hold in every commutative ring, including characteristic 2; proofs by
-- `Ring.IntegerSolver` on the entries (`Matrix.TwoByTwoExpanded`).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.TwoByTwo {c′ ℓ} (R : CommutativeRing c′ ℓ) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_)


record M : Set c′ where
  constructor mat
  field a b c d : Carrier

_⊗_ : M → M → M
mat a b c d ⊗ mat e f g h = mat (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h)

tr : M → Carrier
tr (mat a b c d) = a + d

det : M → Carrier
det (mat a b c d) = a * d - b * c

-- Entrywise equality.
_≋_ : M → M → Set ℓ
mat a b c d ≋ mat e f g h = (a ≈ e) × (b ≈ f) × (c ≈ g) × (d ≈ h)

open import Matrix.TwoByTwoExpanded R



trace-cyclic : ∀ A B → tr (A ⊗ B) ≈ tr (B ⊗ A)
trace-cyclic (mat a b c d) (mat e f g h) = e-cyc a b c d e f g h

det-mul : ∀ A B → det (A ⊗ B) ≈ det A * det B
det-mul (mat a b c d) (mat e f g h) = e-det a b c d e f g h

trace-square : ∀ A → tr A * tr A - tr (A ⊗ A) ≈ det A + det A
trace-square (mat a b c d) = e-sq a b c d

cayley-hamilton : ∀ A → let open M (A ⊗ A) renaming (a to p; b to q; c to r; d to s); open M A in
  (p - tr A * a + det A ≈ 0#) × (q - tr A * b ≈ 0#) × (r - tr A * c ≈ 0#) × (s - tr A * d + det A ≈ 0#)
cayley-hamilton (mat a b c d) = ch0 a b c d , ch1 a b c d , ch2 a b c d , ch3 a b c d

rank-two : ∀ A B C →
  tr A * tr B * tr C - tr A * tr (B ⊗ C) - tr B * tr (C ⊗ A) - tr C * tr (A ⊗ B)
    + tr (A ⊗ (B ⊗ C)) + tr (A ⊗ (C ⊗ B)) ≈ 0#
rank-two (mat a b c d) (mat e f g h) (mat i j k l) = e-r2 a b c d e f g h i j k l
