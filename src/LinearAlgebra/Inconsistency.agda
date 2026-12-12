{-# OPTIONS --safe --without-K #-}
-- Checkable certificates for linear systems over a discrete field.
--
-- For A (m × n) and b, exactly one of the following holds (`certify`):
--   * a solution x with A·x = b;
--   * a certificate y with yA = 0 and y·b ≠ 0.
-- A certificate refutes every solution: y·b = y·(Ax) = (yA)·x = 0
-- (`refutes`). Both outcomes are checked by evaluating products, without
-- repeating the elimination. This is `Factorization.alternative` applied
-- to Aᵀ and b: b lies in the row span of Aᵀ iff A·x = b is solvable.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter IV, §3; the field analogue of Farkas' lemma.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.Inconsistency {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.Factorization isField _≟_ inverse using (alternative; kernel-mono)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#; *-comm)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)

transpose : ∀ {m n} → Matrix m n → Matrix n m
transpose M j i = M i j

Solves : ∀ {m n} → Matrix m n → Row m → Row n → Set
Solves M b x = ∀ i → dot (M i) x ≡ b i

-- y annihilates the columns of M (yM = 0) but not b.
Certificate : ∀ {m n} → Matrix m n → Row m → Row m → Set
Certificate M b y = Kernel (transpose M) y × dot b y ≢ 0#

private
  dot-comm : ∀ {n} (r x : Row n) → dot r x ≡ dot x r
  dot-comm r x = sum-cong-≋ (λ i → *-comm (r i) (x i))

certify : ∀ {m n} (M : Matrix m n) (b : Row m) → Σ (Row n) (Solves M b) ⊎ Σ (Row m) (Certificate M b)
certify M b with alternative (transpose M) b
... | inj₁ (x , eq) = inj₁ (x , λ i → trans (dot-comm (M i) x) (sym (eq i)))
... | inj₂ (y , kernel , sep) = inj₂ (y , kernel , sep)

refutes : ∀ {m n} (M : Matrix m n) (b y : Row m) → Certificate M b y → ∀ x → Solves M b x → ⊥
refutes M b y (kernel , sep) x sol = sep (kernel-mono (transpose M) x b (λ i → trans (sym (sol i)) (dot-comm (M i) x)) y kernel)

