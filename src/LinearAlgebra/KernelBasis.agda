{-# OPTIONS --safe --without-K #-}
-- Kernel generators and coordinates of a matrix as matrices.
--
-- For H : m × n let K = `EncodeLinear.matrix` of the echelon shape of H
-- (n × ν, ν = nullity) and S the matrix of the coordinate projection
-- (ν × n). Then
--   H·K = 0,   S·K = I_ν,   K·S·x = x whenever H·x = 0.
-- The first two say that the columns of K are kernel vectors with
-- independent free coordinates; the third says they span the kernel.
-- Everything is derived from `Elimination.Solve` (`sound`, `unique`,
-- `reconstruct`) and `EncodeLinear.encode-matrix`; there is no second
-- kernel solver.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KernelBasis {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Functional using () renaming (_∷_ to cons)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse
  using (Matrix; Row; Field; Echelon; end; free; pivot; project; free-count; dot; dot-cong; module Solve; _≐_)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (matrix; encode-matrix)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col)
open CommutativeRing Field using (_+_; _*_; 0#; 1#; zeroˡ; *-identityˡ; +-identityˡ; +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to zeros)

-- Matrix of the coordinate projection: row i picks the i-th free column.
smatrix : ∀ {n} (e : Echelon n) → Fin.Fin (free-count e) → Row n
smatrix (free e) Fin.zero = cons 1# (λ _ → 0#)
smatrix (free e) (Fin.suc i) = cons 0# (smatrix e i)
smatrix (pivot r e) i = cons 0# (smatrix e i)

head0 : ∀ a s → 0# * a + s ≡ s
head0 a s = trans (cong (_+ s) (zeroˡ a)) (+-identityˡ s)

project-smatrix : ∀ {n} (e : Echelon n) (x : Row n) → project e x ≐ (λ i → dot (smatrix e i) x)
project-smatrix end x ()
project-smatrix {suc n} (free e) x Fin.zero = sym (trans (cong₂ _+_ (*-identityˡ _) (trans (sum-cong-≋ {n} (λ k → zeroˡ _)) (zeros n))) (+-identityʳ _))
project-smatrix (free e) x (Fin.suc i) = trans (project-smatrix e (λ k → x (Fin.suc k)) i)
  (sym (head0 (x Fin.zero) (dot (smatrix e i) (λ k → x (Fin.suc k)))))
project-smatrix (pivot r e) x i = trans (project-smatrix e (λ k → x (Fin.suc k)) i)
  (sym (head0 (x Fin.zero) (dot (smatrix e i) (λ k → x (Fin.suc k)))))

module _ {m n} (H : Matrix m n) where
  private
    module S = Solve H
    e = S.e
    unit : Fin.Fin S.nullity → Row S.nullity
    unit k l = Id S.nullity l k

  -- Generators K (n × ν) and coordinates (ν × n).
  K : Matrix n S.nullity
  K = matrix e

  Coord : Matrix S.nullity n
  Coord = smatrix e

  private
    column : ∀ k j → K j k ≡ S.generate (unit k) j
    column k j = trans (sym (dot-col (K j) k)) (sym (encode-matrix e (unit k) j))

  kernel-generators : ∀ i k → (H ∙ K) i k ≡ 0#
  kernel-generators i k = trans (dot-cong (H i) (column k)) (S.sound (unit k) i)

  coordinates-of-generators : ∀ i k → (Coord ∙ K) i k ≡ Id S.nullity i k
  coordinates-of-generators i k = trans (dot-cong (Coord i) (column k))
    (trans (sym (project-smatrix e (S.generate (unit k)) i)) (S.unique (unit k) i))

  generators-span : ∀ x → (∀ i → dot (H i) x ≡ 0#) → ∀ j → dot (K j) (λ i → dot (Coord i) x) ≡ x j
  generators-span x ker j = trans (sym (dot-cong (K j) (project-smatrix e x)))
    (trans (sym (encode-matrix e (project e x) j)) (S.reconstruct x ker j))
