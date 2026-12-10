{-# OPTIONS --safe --without-K #-}
-- Vanishing certificates for integer determinants.
--
-- For an integer matrix A with rows rᵢ (`hadamard-ℤ`):
--
--   det(A)² ≤ ‖r₁‖² ⋯ ‖r_n‖².
--
-- Hadamard's inequality holds over ℚ (`Matrix.HadamardField`). The
-- embedding ι : ℤ → ℚ is a ring homomorphism, so ι(det A) = det(ι ∘ A)
-- (`Matrix.Determinant.Hom.det-hom`), and ι reflects ≤.
--
-- `vanishing`: if N ∣ det A and ∏ ‖rᵢ‖² < N², then det A = 0. The only
-- multiple of N whose square is below N² is 0 (`small-multiple`).
-- Divisibility usually comes from a congruence: det A ≡ det B (mod N) for
-- A ≡ B (mod N), by `det-hom` into ℤ/N.
-- Provenance: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/Algebra/Order/Group/Unbundled/Int.lean, `Int.eq_zero_of_abs_lt_dvd`
--   (|x| < m, m ∣ x ⇒ x = 0; here in squared form), used in grh
--   (lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207)
--   grh/src/Lib/Shimura/HeckeTower/HeckeData.lean.
module Matrix.VanishingCertificate where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
import Data.Nat.Divisibility as ℕD
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; +_; ∣_∣; _≤_; _<_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Divisibility using (_∣_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate)
open import Data.Vec.Properties using (tabulate-∘)
open import Data.Empty using (⊥-elim)
import Data.Rational.Base as ℚ
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.IntegerRational
open import Algebra.Bundles using (CommutativeRing)
import Algebra.RationalOrder as QO
import Matrix.Hadamard ℤP.+-*-commutativeRing ordered square-nonneg as HZ
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det; Row)
import Matrix.Determinant QP.+-*-commutativeRing as DQ
open import Matrix.Determinant.Hom ℤP.+-*-commutativeRing QP.+-*-commutativeRing ι isRingHomomorphism
  using (det-hom; sum-hom)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Decidable.Core using (yes; no)

private
  zero-or-unit : ∀ p → p ≡ ℚ.0ℚ ⊎ Σ ℚ.ℚ (λ q → p ℚ.* q ≡ ℚ.1ℚ)
  zero-or-unit p with p QP.≟ ℚ.0ℚ
  ... | yes e = inj₁ e
  ... | no ne = inj₂ (ℚ.1/_ p {{ℚ.≢-nonZero ne}} , QP.*-inverseʳ p {{ℚ.≢-nonZero ne}})

import Matrix.HadamardField
module HQ = Matrix.HadamardField QP.+-*-commutativeRing QO.ordered QO.square-nonneg QP.≤-antisym zero-or-unit
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing)
  using (sum-cong-≋)

------------------------------------------------------------------------
-- Integer Hadamard

private
  norms-hom : ∀ {k d} (rs : Vec (Row k) d) → ι (HZ.norms rs) ≡ HQ.norms (map (λ r j → ι (r j)) rs)
  norms-hom [] = refl
  norms-hom {k} (r ∷ rs) = trans (*-homo (HZ.dot r r) (HZ.norms rs))
    (cong₂ ℚ._*_ (trans (sum-hom (λ l → r l ℤ.* r l)) (sum-cong-≋ {k} (λ l → *-homo (r l) (r l)))) (norms-hom rs))

hadamard-ℤ : ∀ {n} (A : Fin n → Row n) → det A ℤ.* det A ≤ HZ.norms (tabulate A)
hadamard-ℤ A = reflect-≤ (subst₂ ℚ._≤_ (sym lhs) (sym rhs) (HQ.hadamard HQ.projection B))
  where
  B = λ i j → ι (A i j)
  lhs : ι (det A ℤ.* det A) ≡ DQ.det B ℚ.* DQ.det B
  lhs = trans (*-homo (det A) (det A)) (cong₂ ℚ._*_ (det-hom A) (det-hom A))
  rhs : ι (HZ.norms (tabulate A)) ≡ HQ.norms (tabulate B)
  rhs = trans (norms-hom (tabulate A)) (cong HQ.norms (sym (tabulate-∘ (λ r j → ι (r j)) A)))

------------------------------------------------------------------------
-- Small multiples vanish

small-multiple : ∀ {N x} → N ∣ x → x ℤ.* x < N ℤ.* N → x ≡ 0ℤ
small-multiple {N} {x} N∣x sq with ∣ x ∣ ℕP.≟ 0
... | yes z = ℤP.∣i∣≡0⇒i≡0 z
... | no nz = ⊥-elim (ℕP.<⇒≱ (ℤP.drop‿+<+ (subst₂ _<_ (as-nat x) (as-nat N) sq))
    (ℕP.*-mono-≤ N≤x N≤x))
  where
  open import Relation.Nullary.Decidable.Core using (yes; no)
  -- A square equals + ∣x∣².
  as-nat : ∀ y → y ℤ.* y ≡ + (∣ y ∣ ℕ.* ∣ y ∣)
  as-nat y = trans (sym (ℤP.0≤i⇒+∣i∣≡i (square-nonneg y))) (cong +_ (ℤP.abs-* y y))
  N≤x : ∣ N ∣ ℕ.≤ ∣ x ∣
  N≤x = ℕD.∣⇒≤ {{ℕ.≢-nonZero nz}} N∣x

vanishing : ∀ {n N} (A : Fin n → Row n) → N ∣ det A → HZ.norms (tabulate A) < N ℤ.* N → det A ≡ 0ℤ
vanishing {N = N} A N∣det small = small-multiple {N = N} N∣det (ℤP.≤-<-trans (hadamard-ℤ A) small)
