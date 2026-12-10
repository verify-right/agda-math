{-# OPTIONS --safe --without-K #-}
-- Hadamard's inequality for Gram determinants over ordered commutative
-- rings, without square roots.
--
-- For rows r₁, …, r_d in Rᵏ, write G = (⟨rᵢ, rⱼ⟩) for the Gram matrix and
-- ‖r‖² = ⟨r, r⟩. Then (`hadamard-gram`)
--
--   det G ≤ ‖r₁‖² ⋯ ‖r_d‖².
--
-- The proof is one step of Gram–Schmidt, applied recursively. Replace each
-- later row y by y′ = y + c·r₁, with c chosen so that ⟨y′, r₁⟩ = 0.
--   * det G is unchanged: by Cauchy–Binet (`Matrix.GramDeterminant.gram`),
--     det G = Σ_S det(A^S)², and each maximal minor is invariant under the
--     shear (`Matrix.Determinant.Block.D-shear`).
--   * The new Gram matrix has first column (‖r₁‖², 0, …, 0), so
--     `det-block` gives det G = ‖r₁‖² · det G′, where G′ is the Gram matrix
--     of the rows y′.
--   * ‖y′‖² + c²‖r₁‖² = ‖y‖², hence ‖y′‖² ≤ ‖y‖² (`shrink`).
--
-- The coefficient c is an explicit input (`Projection`). Over an ordered
-- field it exists: take c = −⟨y, r₁⟩/‖r₁‖², or c = 0 when r₁ = 0. Module
-- `Matrix.HadamardField` constructs it from a zero test and antisymmetry.
-- No square roots or real numbers are used. For a square matrix A the
-- Gram matrix of its rows is AAᵀ, so det(A)² ≤ ∏ ‖rᵢ‖² (`hadamard`).
--
-- Provenance: grh (lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207),
--   grh/src/Lib/General/LinearAlgebra/MinorProducts.lean,
--   `New.hadamard_det_inequality` (|det z| ≤ ∏ zᵢᵢ for positive semidefinite
--   complex z). This module is the specialization to Gram matrices
--   z = AAᵀ over ordered commutative rings, with a constructive proof by
--   orthogonal projection instead of eigenvalues.
-- Reference: J. Hadamard, Résolution d'une question relative aux
--   déterminants, Bull. Sci. Math. 17 (1893) 240–246; R. A. Horn and
--   C. R. Johnson, Matrix Analysis, 2nd ed., CUP 2013, Theorem 7.8.1.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Matrix.Hadamard {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x)) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ; zero; suc)
import Level
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate; zipWith)
open import Data.Vec.Properties using (lookup-map; tabulate∘lookup)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Matrix.Base semiring using (Matrix)
open import Matrix.Determinant R
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.CauchyBinet R using (restrict; increasing-weight)
open import Matrix.GramDeterminant R using (transposed; gram)
open import Matrix.Determinant.Block R using (sheared; D-shear; det-block)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

private
  variable k d : ℕ

dot : Row k → Row k → Carrier
dot x y = sum (λ l → x l * y l)

-- ‖r₁‖² ⋯ ‖r_d‖².
norms : Vec (Row k) d → Carrier
norms [] = 1#
norms (r ∷ rs) = dot r r * norms rs

-- The Gram matrix of a list of rows.
Gram : Vec (Row k) d → Matrix d d
Gram rs i j = dot (lookup rs i) (lookup rs j)

-- A coefficient making y + c·x orthogonal to x.
Projection : Set (c Level.⊔ ℓ)
Projection = ∀ {k} (x y : Row k) → Σ Carrier (λ c → dot (λ l → y l + c * x l) x ≈ 0#)

------------------------------------------------------------------------
-- Positivity

private
  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {zero} h = ≤-refl
  sum-nonneg {suc n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h Fin.zero) (sum-nonneg (λ i → h (Fin.suc i))))

norm-nonneg : (x : Row k) → 0# ≤ dot x x
norm-nonneg x = sum-nonneg (λ l → square-nonneg (x l))

norms-nonneg : (rs : Vec (Row k) d) → 0# ≤ norms rs
norms-nonneg [] = 0≤1
norms-nonneg (r ∷ rs) = mul-nonneg (norm-nonneg r) (norms-nonneg rs)

------------------------------------------------------------------------
-- Projection shrinks norms: ‖y + cx‖² + c²‖x‖² = ‖y‖² + 2c⟨y + cx, x⟩.

shrink : (x y : Row k) (c : Carrier) → dot (λ l → y l + c * x l) x ≈ 0# →
  dot (λ l → y l + c * x l) (λ l → y l + c * x l) ≤ dot y y
shrink {k} x y c orth = ≤-trans (≤-reflexive (sym (+-identityʳ _)))
  (≤-trans (+-mono ≤-refl (mul-nonneg (square-nonneg c) (norm-nonneg x))) (≤-reflexive pythagoras))
  where
  y′ = λ l → y l + c * x l
  pythagoras : dot y′ y′ + c * c * dot x x ≈ dot y y
  pythagoras = begin
    dot y′ y′ + c * c * dot x x
      ≈⟨ +-congˡ (*-distribˡ-sum {k} (c * c) _) ⟩
    dot y′ y′ + sum (λ l → c * c * (x l * x l))
      ≈⟨ ∑-distrib-+ {k} _ _ ⟨
    sum (λ l → y′ l * y′ l + c * c * (x l * x l))
      ≈⟨ sum-cong-≋ {k} (λ l → solve 3 (λ y c x → (y :+ c :* x) :* (y :+ c :* x) :+ c :* c :* (x :* x)
                                             := y :* y :+ (c :+ c) :* ((y :+ c :* x) :* x)) refl (y l) c (x l)) ⟩
    sum (λ l → y l * y l + (c + c) * (y′ l * x l))
      ≈⟨ ∑-distrib-+ {k} _ _ ⟩
    dot y y + sum (λ l → (c + c) * (y′ l * x l))
      ≈⟨ +-congˡ (*-distribˡ-sum {k} (c + c) _) ⟨
    dot y y + (c + c) * dot y′ x
      ≈⟨ +-congˡ (trans (*-congˡ orth) (zeroʳ _)) ⟩
    dot y y + 0#
      ≈⟨ +-identityʳ _ ⟩
    dot y y ∎

------------------------------------------------------------------------
-- One Gram–Schmidt step

module Step (proj : Projection) where

  coefficients : Row k → Vec (Row k) d → Vec Carrier d
  coefficients x [] = []
  coefficients x (y ∷ ys) = proj₁ (proj x y) ∷ coefficients x ys

  orthogonalize : Row k → Vec (Row k) d → Vec (Row k) d
  orthogonalize x ys = sheared x (coefficients x ys) ys

  orthogonal : (x : Row k) (ys : Vec (Row k) d) → ∀ i → dot (lookup (orthogonalize x ys) i) x ≈ 0#
  orthogonal x (y ∷ ys) Fin.zero = proj₂ (proj x y)
  orthogonal x (y ∷ ys) (Fin.suc i) = orthogonal x ys i

  shorter : (x : Row k) (ys : Vec (Row k) d) → norms (orthogonalize x ys) ≤ norms ys
  shorter x [] = ≤-refl
  shorter x (y ∷ ys) = ≤-trans (*-mono-nonneg (norm-nonneg (λ l → y l + proj₁ (proj x y) * x l)) (shorter x ys))
    (≤-trans (≤-reflexive (*-comm _ _))
      (≤-trans (*-mono-nonneg (norms-nonneg ys) (shrink x y (proj₁ (proj x y)) (proj₂ (proj x y))))
        (≤-reflexive (*-comm _ _))))

------------------------------------------------------------------------
-- Gram determinants as determinants of Gram matrices

private
  gram-D : (rs : Vec (Row k) d) → D (rows-times rs (transposed rs)) ≈ det (Gram rs)
  gram-D {d = d} rs = trans (reflexive (P.cong D (P.sym (tabulate∘lookup (rows-times rs (transposed rs))))))
    (det-cong (λ i j → reflexive (P.cong (λ r → r j) (lookup-map i (λ r j → sum (λ l → r l * transposed rs l j)) rs))))

  restrict-sheared : ∀ {e} (S : Vec (Fin k) e) (x : Row k) (cs : Vec Carrier d) (ys : Vec (Row k) d) →
    map (restrict S) (sheared x cs ys) P.≡ sheared (restrict S x) cs (map (restrict S) ys)
  restrict-sheared S x [] [] = P.refl
  restrict-sheared S x (c ∷ cs) (y ∷ ys) = P.cong (_ ∷_) (restrict-sheared S x cs ys)

-- Shearing the later rows by the first leaves the Gram determinant fixed.
gram-shear : (x : Row k) (cs : Vec Carrier d) (ys : Vec (Row k) d) →
  det (Gram (x ∷ sheared x cs ys)) ≈ det (Gram (x ∷ ys))
gram-shear {k = k} {d = d} x cs ys = begin
  det (Gram (x ∷ sheared x cs ys))
    ≈⟨ gram-D (x ∷ sheared x cs ys) ⟨
  D (rows-times (x ∷ sheared x cs ys) (transposed (x ∷ sheared x cs ys)))
    ≈⟨ gram (x ∷ sheared x cs ys) ⟩
  box {m = k} {d = suc d} (λ S → increasing-weight S * (minor S (x ∷ sheared x cs ys) * minor S (x ∷ sheared x cs ys)))
    ≈⟨ box-cong {d = suc d} {F = λ S → increasing-weight S * (minor S (x ∷ sheared x cs ys) * minor S (x ∷ sheared x cs ys))} (λ S → *-congˡ (*-cong (same S) (same S))) ⟩
  box {m = k} {d = suc d} (λ S → increasing-weight S * (minor S (x ∷ ys) * minor S (x ∷ ys)))
    ≈⟨ gram (x ∷ ys) ⟨
  D (rows-times (x ∷ ys) (transposed (x ∷ ys)))
    ≈⟨ gram-D (x ∷ ys) ⟩
  det (Gram (x ∷ ys)) ∎
  where
  minor : Vec (Fin k) (suc d) → Vec (Row k) (suc d) → Carrier
  minor S rs = D (map (restrict S) rs)
  same : ∀ S → minor S (x ∷ sheared x cs ys) ≈ minor S (x ∷ ys)
  same S = trans (reflexive (P.cong (λ w → D (restrict S x ∷ w)) (restrict-sheared S x cs ys)))
    (D-shear (restrict S x) cs (map (restrict S) ys))

------------------------------------------------------------------------
-- Hadamard's inequality

module _ (proj : Projection) where
  open Step proj

  hadamard-gram : (rs : Vec (Row k) d) → det (Gram rs) ≤ norms rs
  hadamard-gram [] = ≤-reflexive (*-identityˡ 1#)
  hadamard-gram (x ∷ ys) = ≤-trans (≤-reflexive (begin
      det (Gram (x ∷ ys))
        ≈⟨ gram-shear x (coefficients x ys) ys ⟨
      det (Gram (x ∷ ys′))
        ≈⟨ det-block (Gram (x ∷ ys′)) (orthogonal x ys) ⟩
      dot x x * det (Gram ys′) ∎))
    (≤-trans (*-mono-nonneg (norm-nonneg x) (hadamard-gram ys′)) (*-mono-nonneg (norm-nonneg x) (shorter x ys)))
    where ys′ = orthogonalize x ys

  -- det(A)² ≤ ∏ ‖rᵢ‖² for a square matrix with rows rᵢ.
  hadamard : ∀ {n} (A : Matrix n n) → det A * det A ≤ norms (tabulate A)
  hadamard A = ≤-trans (≤-reflexive (begin
      det A * det A
        ≈⟨ *-congˡ (det-transpose A) ⟨
      det A * det (λ i j → A j i)
        ≈⟨ det-mul A (λ i j → A j i) ⟨
      det (λ i j → sum (λ l → A i l * A j l))
        ≈⟨ det-cong (λ i j → reflexive (P.sym (P.cong₂ dot (lookup∘tabulate A i) (lookup∘tabulate A j)))) ⟩
      det (Gram (tabulate A)) ∎))
    (hadamard-gram (tabulate A))
    where open import Data.Vec.Properties using (lookup∘tabulate)
