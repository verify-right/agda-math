{-# OPTIONS --safe --without-K #-}
-- Flattening a matrix of matrices into one matrix.
--
-- A block matrix K has blocks K a b : Matrix j k for a < m, b < n. Its
-- flattening has entry K a b i l at row combine a i and column combine b l
-- (`flatten-entry`). Results:
--   * flattening turns the block product into the matrix product:
--     flat (K ⊙ L) = flat K · flat L                       (`flatten-mul`);
--   * flattening commutes with transposition (`flatten-transpose`);
--   * blocks A a b · B is the Kronecker product: flat = A ⊗ B (`flatten-kronecker`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/BlockArrayCode.lean,
--   `blockFlatten_mul`, `blockFlatten_transpose`, `blockFlatten_kronecker_one_left`
--   (generalized from 1 ⊗ M to A ⊗ B; Fin index sets).
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.BlockFlatten {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_×_; _,_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Kronecker R

Block : ℕ → ℕ → ℕ → ℕ → Set c
Block m n j k = Fin m → Fin n → Matrix j k

private
  at : ∀ {m n j k} → Block m n j k → Fin m × Fin j → Fin n × Fin k → Carrier
  at K (a , i) (b , l) = K a b i l

flatten : ∀ {m n j k} → Block m n j k → Matrix (m ℕ.* j) (n ℕ.* k)
flatten {m} {n} {j} {k} K x y = at K (remQuot {m} j x) (remQuot {n} k y)

flatten-entry : ∀ {m n j k} (K : Block m n j k) a b i l →
  flatten K (combine a i) (combine b l) P.≡ K a b i l
flatten-entry {j = j} {k} K a b i l = P.cong₂ (at K) (remQuot-combine {k = j} a i) (remQuot-combine {k = k} b l)

-- The block product: Σ_b K a b · L b c, entrywise.
_⊙_ : ∀ {m n p j k l} → Block m n j k → Block n p k l → Block m p j l
(K ⊙ L) a c = λ i r → sum (λ b → (K a b · L b c) i r)

flatten-mul : ∀ {m n p j k l} (K : Block m n j k) (L : Block n p k l) →
  flatten (K ⊙ L) ≋ flatten K · flatten L
flatten-mul {m} {n} {p} {j} {k} {l} K L = by-pairs {m} {p} {j} {l} λ a c i r → begin
  flatten (K ⊙ L) (combine a i) (combine c r)
    ≡⟨ flatten-entry (K ⊙ L) a c i r ⟩
  sum {n} (λ b → sum {k} (λ s → K a b i s * L b c s r))
    ≈⟨ sum-cong-≋ {n} (λ b → sum-cong-≋ {k} (λ s →
         reflexive (P.sym (P.cong₂ _*_ (flatten-entry K a b i s) (flatten-entry L b c s r))))) ⟩
  sum {n} (λ b → sum {k} (λ s → flatten K (combine a i) (combine b s) * flatten L (combine b s) (combine c r)))
    ≈⟨ sum-combine n _ ⟨
  (flatten K · flatten L) (combine a i) (combine c r)  ∎

flatten-transpose : ∀ {m n j k} (K : Block m n j k) → flatten (λ b a → (K a b) ᵀ) ≋ (flatten K) ᵀ
flatten-transpose K x y = refl

flatten-kronecker : ∀ {m n j k} (A : Matrix m n) (B : Matrix j k) →
  flatten (λ a b i l → A a b * B i l) ≋ A ⊗ B
flatten-kronecker A B x y = refl
