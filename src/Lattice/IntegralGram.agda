{-# OPTIONS --safe --without-K #-}
-- Gram determinants of integer vectors are integers.
--
-- For integer vectors b₀, …, b_{k−1} ∈ ℤⁿ, the Gram determinant computed in ℚ
-- after embedding (ι : ℤ → ℚ) is the embedding of the integer Gram
-- determinant (`integral`), because ι is a ring homomorphism
-- (`Matrix.Determinant.Hom.det-hom`) and commutes with the sums defining
-- the Gram entries. Combined with `Lattice.GramDeterminantProduct`,
--   ∏ⱼ ‖b*ⱼ‖² = ι(det (⟨bᵢ, bₗ⟩)ᵢₗ)                              (`product-integral`),
-- so the product of the squared Gram–Schmidt lengths of an integer basis is
-- an integer. Applied to the prefixes b₀, …, b_{i−1}, this is the
-- integrality of the potential in the termination proof of LLL.
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, "Factoring
-- polynomials with rational coefficients", Math. Ann. 261 (1982),
-- 515–534, §1.
module Lattice.IntegralGram where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.IntegerRational using (ι; isRingHomomorphism)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Properties.CommutativeMonoid.Sum as Sum
module ℤS = Sum (CommutativeRing.+-commutativeMonoid ℤP.+-*-commutativeRing)
module ℚS = Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing)
import Matrix.Determinant ℤP.+-*-commutativeRing as Dℤ
import Matrix.Determinant QP.+-*-commutativeRing as Dℚ
open import Matrix.Determinant.Hom ℤP.+-*-commutativeRing QP.+-*-commutativeRing ι isRingHomomorphism using (det-hom; sum-hom)
open import Lattice.Rational using (division; dot; anisotropic)
import Lattice.GramDeterminantProduct
import Lattice.GramSchmidt
open import Matrix.Determinant.Triangular QP.+-*-commutativeRing using (prod)

module _ {n k : ℕ} (b : Fin k → Fin n → ℤ) where

  open Lattice.GramDeterminantProduct QP.+-*-commutativeRing division (dot n) using (gram; gram-product)

  -- Integer Gram matrix.
  gramℤ : Fin k → Fin k → ℤ
  gramℤ i l = ℤS.sum (λ j → b i j ℤ.* b l j)

  embed : Fin k → Fin n → ℚ
  embed i j = ι (b i j)

  private
    entries : ∀ i l → ι (gramℤ i l) ≡ gram embed i l
    entries i l = trans (sum-hom {n} (λ j → b i j ℤ.* b l j))
      (ℚS.sum-cong-≋ {n} (λ j → IsRingHomomorphism.*-homo isRingHomomorphism (b i j) (b l j)))

  integral : Dℚ.det (gram embed) ≡ ι (Dℤ.det gramℤ)
  integral = sym (trans (det-hom gramℤ) (Dℚ.det-cong entries))

  open Lattice.GramSchmidt.Orthogonalize QP.+-*-commutativeRing division (dot n) using (gram-schmidt)

  product-integral : prod (λ j → ℚS.sum (λ i → gram-schmidt embed j i ℚ.* gram-schmidt embed j i))
                     ≡ ι (Dℤ.det gramℤ)
  product-integral = trans (sym (gram-product (anisotropic n) embed)) integral
