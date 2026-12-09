{-# OPTIONS --safe --without-K #-}
-- The trace is invariant under cyclic permutation of products; hence the
-- trace of a commutator vanishes.
--   tr (AB) = tr (BA)                       (`trace-mul-comm`, A : m×n, B : n×m)
--   tr (ABC) = tr (CAB)                     (`trace-mul-cycle`)
--   tr (XY − YX) = 0                        (`trace-commutator`)
-- Provenance:
--   Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Trace.lean, `Matrix.trace_mul_comm`,
--   `Matrix.trace_mul_cycle`;
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/LinearAlgebra/Matrix/CommutatorTrace.lean,
--   `trace_commutator`.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Trace {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CSum
open import Matrix.Ring ring using (sum-neg)

tr : ∀ {n} → Matrix n n → Carrier
tr M = sum (λ i → M i i)

trace-mul-comm : ∀ {m n} (A : Matrix m n) (B : Matrix n m) → tr (A · B) ≈ tr (B · A)
trace-mul-comm {m} {n} A B = begin
  sum {m} (λ i → sum {n} (λ k → A i k * B k i))  ≈⟨ ∑-comm {m} {n} _ ⟩
  sum {n} (λ k → sum {m} (λ i → A i k * B k i))  ≈⟨ sum-cong-≋ {n} (λ k → sum-cong-≋ {m} (λ i → *-comm _ _)) ⟩
  sum {n} (λ k → sum {m} (λ i → B k i * A i k))  ∎

trace-mul-cycle : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) (C : Matrix p m) →
  tr (A · B · C) ≈ tr (C · A · B)
trace-mul-cycle A B C = begin
  tr (A · B · C)    ≈⟨ trace-mul-comm (A · B) C ⟩
  tr (C · (A · B))  ≈⟨ sum-cong-≋ (λ i → ·-assoc C A B i i) ⟨
  tr (C · A · B)    ∎

-- Entrywise difference of square matrices.
_⊖_ : ∀ {n} → Matrix n n → Matrix n n → Matrix n n
(A ⊖ B) i j = A i j - B i j

trace-sub : ∀ {n} (A B : Matrix n n) → tr (A ⊖ B) ≈ tr A - tr B
trace-sub {n} A B = begin
  sum (λ i → A i i - B i i)           ≈⟨ CSum.∑-distrib-+ (λ i → A i i) (λ i → - B i i) ⟩
  tr A + sum (λ i → - B i i)          ≈⟨ +-cong refl (sum-neg (λ i → B i i)) ⟩
  tr A - tr B                         ∎

trace-commutator : ∀ {n} (X Y : Matrix n n) → tr ((X · Y) ⊖ (Y · X)) ≈ 0#
trace-commutator X Y = begin
  tr ((X · Y) ⊖ (Y · X))        ≈⟨ trace-sub (X · Y) (Y · X) ⟩
  tr (X · Y) - tr (Y · X)       ≈⟨ +-cong (trace-mul-comm X Y) refl ⟩
  tr (Y · X) - tr (Y · X)       ≈⟨ -‿inverseʳ _ ⟩
  0#                            ∎
