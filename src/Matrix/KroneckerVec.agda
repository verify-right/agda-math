{-# OPTIONS --safe --without-K #-}
-- Column vectorization and Roth's column lemma.
--
-- vec X stacks the columns of X : m × n into a vector indexed by
-- Fin (n * m), with vec X (combine j i) = X i j (`vec-entry`). Then
--   (B ⊗ A) · vec X = vec (A X Bᵀ)            (`kronecker-mulVec-vec`),
-- for A : l × m, X : m × n, B : p × n over a commutative semiring.
-- The vectorization of an outer product is a Kronecker product of vectors:
--   vec (w uᵀ) (combine j i) = u j · w i       (`vec-outer`).
-- Provenance:
--   Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Vec.lean, `Matrix.kronecker_mulVec_vec`;
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/LinearAlgebra/Matrix/KroneckerVec.lean,
--   `PaperLib.Matrix.kroneckerVec_eq_vec_vecMulVec`, `vec_unvec`, `unvec_vec`.
-- Reference: W. E. Roth, "On direct product matrices", Bull. AMS 40 (1934),
-- 461–468, doi:10.1090/S0002-9904-1934-05899-3.
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.KroneckerVec {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; uncurry)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Kronecker R

Vector : ℕ → Set c
Vector n = Fin n → Carrier

infix 4 _≐_
_≐_ : ∀ {n} → Vector n → Vector n → Set ℓ
u ≐ v = ∀ i → u i ≈ v i

mulVec : ∀ {m n} → Matrix m n → Vector n → Vector m
mulVec M v i = sum (λ k → M i k * v k)

private
  flip-pair : ∀ {m n} → Matrix m n → Fin n × Fin m → Carrier
  flip-pair X (j , i) = X i j

vec : ∀ {m n} → Matrix m n → Vector (n ℕ.* m)
vec {m} {n} X x = flip-pair X (remQuot {n} m x)

-- unvec is the inverse of vec.
unvec : ∀ {m n} → Vector (n ℕ.* m) → Matrix m n
unvec v i j = v (combine j i)

vec-entry : ∀ {m n} (X : Matrix m n) i j → vec X (combine j i) ≡ X i j
vec-entry {m} X i j = P.cong (flip-pair X) (remQuot-combine {k = m} j i)

unvec-vec : ∀ {m n} (X : Matrix m n) → unvec (vec X) ≋ X
unvec-vec X i j = reflexive (vec-entry X i j)

vec-unvec : ∀ {m n} (v : Vector (n ℕ.* m)) → vec {m} {n} (unvec v) ≐ v
vec-unvec {m} {n} v x = reflexive (P.cong v (combine-remQuot {n} m x))

-- Entrywise claims about vectors over Fin (n * m) reduce to pairs.
by-pairs-vec : ∀ {n m} {u v : Vector (n ℕ.* m)} →
  (∀ j i → u (combine j i) ≈ v (combine j i)) → u ≐ v
by-pairs-vec {n} {m} {u} {v} h x =
  P.subst (λ x → u x ≈ v x) (combine-remQuot {n} m x)
    (h (proj₁ (remQuot {n} m x)) (proj₂ (remQuot {n} m x)))

kronecker-mulVec-vec : ∀ {l m n p} (A : Matrix l m) (X : Matrix m n) (B : Matrix p n) →
  mulVec (B ⊗ A) (vec X) ≐ vec (A · X · B ᵀ)
kronecker-mulVec-vec {l} {m} {n} {p} A X B = by-pairs-vec {p} {l} λ k r → begin
  sum (λ z → (B ⊗ A) (combine k r) z * vec X z)
    ≈⟨ sum-combine n _ ⟩
  sum {n} (λ j → sum {m} (λ i → (B ⊗ A) (combine k r) (combine j i) * vec X (combine j i)))
    ≈⟨ sum-cong-≋ {n} (λ j → sum-cong-≋ {m} (λ i →
         reflexive (P.cong₂ _*_ (entry B A k j r i) (vec-entry X i j)))) ⟩
  sum {n} (λ j → sum {m} (λ i → (B k j * A r i) * X i j))
    ≈⟨ sum-cong-≋ {n} (λ j → sum-cong-≋ {m} (λ i → rearrange (B k j) (A r i) (X i j))) ⟩
  sum {n} (λ j → sum {m} (λ i → A r i * X i j * B k j))
    ≈⟨ sum-cong-≋ {n} (λ j → *-distribʳ-sum {m} (B k j) (λ i → A r i * X i j)) ⟨
  sum {n} (λ j → (A · X) r j * B k j)
    ≡⟨ vec-entry (A · X · B ᵀ) r k ⟨
  vec (A · X · B ᵀ) (combine k r)  ∎
  where
  rearrange : ∀ b a x → (b * a) * x ≈ a * x * b
  rearrange b a x = begin
    (b * a) * x  ≈⟨ *-cong (*-comm b a) refl ⟩
    (a * b) * x  ≈⟨ *-assoc a b x ⟩
    a * (b * x)  ≈⟨ *-cong refl (*-comm b x) ⟩
    a * (x * b)  ≈⟨ *-assoc a x b ⟨
    a * x * b    ∎

-- vec of the outer product w uᵀ.
outer : ∀ {m n} → Vector m → Vector n → Matrix m n
outer w u i j = w i * u j

vec-outer : ∀ {m n} (w : Vector m) (u : Vector n) j i → vec (outer w u) (combine j i) ≈ u j * w i
vec-outer w u j i = trans (reflexive (vec-entry (outer w u) i j)) (*-comm _ _)
