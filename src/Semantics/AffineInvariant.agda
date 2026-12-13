{-# OPTIONS --safe --without-K #-}
-- Conserved affine forms of affine transition systems over 𝔽_q, by
-- linear algebra.
--
-- The update x ↦ Mx + c is the linear map T̂ on homogeneous coordinates
-- x̂ = (1, x) (`homog`, `dot-homog`). An affine form ℓ(x) = a₀ + Σ aᵢ₊₁xᵢ is
-- the row a, and ℓ(Tx) = ℓ(x) for every x iff T̂ᵀa = a (`conserved`,
-- `conserved-affine`): a lies in the fixed space of the transpose.
-- `LinearAlgebra.CommonFixed.Basis` computes this space by elimination
-- and parametrizes all such forms; with several generators T̂₁, …, T̂_g
-- (a nondeterministic choice of updates) it gives the forms conserved by
-- all of them (`synthesized-conserved`). Each conserved form with ℓ(x₀) = 0
-- is an inductive invariant of `Semantics.PolynomialInvariant` (`Affine.preserve`).
-- Cost: one elimination of a (g(k+1)) × (k+1) matrix.
-- Scope. These are the invariants preserved at every state. Invariants
-- preserved only on their own zero set (e.g. Karr's affine relations)
-- need a fixpoint over affine subspaces and are not computed here.
-- For a nonlinear update T the map I ↦ I∘T does not send polynomials of
-- degree ≤ d to themselves, so there is no fixed space of an endomorphism
-- of the degree-≤d polynomials; conserved polynomials I∘T = I are still the
-- kernel of the linear map I ↦ I∘T − I into polynomials of higher degree,
-- but the construction above does not apply to them.
-- Reference: M. Karr, Affine relationships among variables of a program,
--   Acta Informatica 6 (1976); LinearAlgebra.CommonFixed for the fixed space.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Semantics.AffineInvariant {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base as Vec using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.List.Base using (_++_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; dot; dot-cong; Field)
open import LinearAlgebra.Inconsistency isField _≟_ inverse using (transpose)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.CommonFixed isField _≟_ inverse using (Fixed; module Basis; kernel→fixed)
open import Certificate.Macaulay isField using (SPoly; evalS; scale; eval-scale; eval-++)
open import Certificate.GridInterpolation isField inverse using (sumS; eval-sumS; varS; eval-varS; constS; eval-constS)
open import Semantics.PolynomialInvariant isField inverse using (apply; module System)
open CommutativeRing Field using (_+_; _*_; 0#; 1#; *-comm; *-identityˡ; *-identityʳ; zeroˡ; +-identityʳ; +-comm)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)
  renaming (sum-replicate-zero to zeros)

----------------------------------------------------------------------
-- Conserved forms of a linear map

dot-comm : ∀ {n} (r s : Row n) → dot r s ≡ dot s r
dot-comm {n} r s = sum-cong-≋ {n} (λ i → *-comm (r i) (s i))

-- ℓ(Nx) = ℓ(x) for all x when Nᵀa = a.
conserved : ∀ {n} (N : Matrix n n) (a : Row n) → Fixed (transpose N) a →
  ∀ x → dot a (λ j → dot (N j) x) ≡ dot a x
conserved {n} N a fix x = trans (dot-dot a N x)
  (sum-cong-≋ {n} (λ k → cong (_* x k) (trans (dot-comm a (λ j → N j k)) (fix k))))

----------------------------------------------------------------------
-- Affine maps in homogeneous coordinates

-- The matrix of x ↦ Mx + c on (1, x).
homog : ∀ {k} → Matrix k k → Row k → Matrix (suc k) (suc k)
homog M c F.zero F.zero = 1#
homog M c F.zero (F.suc j) = 0#
homog M c (F.suc i) F.zero = c i
homog M c (F.suc i) (F.suc j) = M i j

aug : ∀ {k} → Row k → Row (suc k)
aug x F.zero = 1#
aug x (F.suc i) = x i

affine : ∀ {k} → Matrix k k → Row k → Row k → Row k
affine M c x i = dot (M i) x + c i

dot-homog : ∀ {k} (M : Matrix k k) c (x : Row k) j → dot (homog M c j) (aug x) ≡ aug (affine M c x) j
dot-homog {k} M c x F.zero = trans (cong₂ _+_ (*-identityˡ 1#) (trans (sum-cong-≋ {k} (λ i → zeroˡ (x i))) (zeros k))) (+-identityʳ 1#)
dot-homog M c x (F.suc i) = trans (cong (_+ dot (M i) x) (*-identityʳ (c i))) (+-comm _ _)

-- ℓ(Tx) = ℓ(x) for every x if T̂ᵀa = a.
conserved-affine : ∀ {k} (M : Matrix k k) c (a : Row (suc k)) → Fixed (transpose (homog M c)) a →
  ∀ x → dot a (aug (affine M c x)) ≡ dot a (aug x)
conserved-affine M c a fix x = trans (dot-cong a (λ j → sym (dot-homog M c x j))) (conserved (homog M c) a fix (aug x))

-- Forms conserved by every generator, from the elimination of their stack.
synthesized-conserved : ∀ {g k} (Ms : F.Fin g → Matrix k k) (cs : F.Fin g → Row k) u i x →
  dot (Basis.generate (λ j → transpose (homog (Ms j) (cs j))) u) (aug (affine (Ms i) (cs i) x))
  ≡ dot (Basis.generate (λ j → transpose (homog (Ms j) (cs j))) u) (aug x)
synthesized-conserved {g} Ms cs u i x = conserved-affine (Ms i) (cs i) a (kernel→fixed As a (Basis.sound As u) i) x
  where
  As = λ j → transpose (homog (Ms j) (cs j))
  a = Basis.generate As u

----------------------------------------------------------------------
-- As polynomial invariants

affineS : ∀ {k} → Row (suc k) → SPoly k
affineS a = sumS (λ i → scale (a (F.suc i)) (varS i)) ++ constS (a F.zero)

eval-affineS : ∀ {k} (a : Row (suc k)) (x : Vec (Fin q) k) → evalS (affineS a) x ≡ dot a (aug (lookup x))
eval-affineS {k} a x = trans (eval-++ (sumS (λ i → scale (a (F.suc i)) (varS i))) (constS (a F.zero)) x)
  (trans (cong₂ _+_
    (trans (eval-sumS (λ i → scale (a (F.suc i)) (varS i)) x)
      (sum-cong-≋ {k} (λ i → trans (eval-scale (a (F.suc i)) (varS i) x) (cong (a (F.suc i) *_) (eval-varS i x)))))
    (eval-constS (a F.zero) x))
    (trans (+-comm _ _) (cong₂ _+_ (sym (*-identityʳ (a F.zero))) refl)))

module Affine {k s : ℕ.ℕ} (M : Matrix k k) (c : Row k) (a : F.Fin s → Row (suc k))
  (fix : ∀ r → Fixed (transpose (homog M c)) (a r)) where

  T : F.Fin k → SPoly k
  T j = affineS (homog M c (F.suc j))

  I : F.Fin s → SPoly k
  I r = affineS (a r)

  step-affine : ∀ (x : Vec (Fin q) k) j → lookup (apply T x) j ≡ affine M c (lookup x) j
  step-affine x j = trans (lookup∘tabulate (λ j → evalS (T j) x) j) (trans (eval-affineS (homog M c (F.suc j)) x) (dot-homog M c (lookup x) (F.suc j)))

  -- Every conserved form is preserved by the update.
  preserve : ∀ x r → evalS (I r) (apply T x) ≡ evalS (I r) x
  preserve x r = trans (eval-affineS (a r) (apply T x))
    (trans (dot-cong (a r) (λ i → aug-cong i))
      (trans (conserved-affine M c (a r) (fix r) (lookup x)) (sym (eval-affineS (a r) x))))
    where
    aug-cong : ∀ i → aug (lookup (apply T x)) i ≡ aug (affine M c (lookup x)) i
    aug-cong F.zero = refl
    aug-cong (F.suc j) = step-affine x j
