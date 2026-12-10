{-# OPTIONS --safe --without-K #-}
-- Traces of powers of AB and BA agree.
--
-- For A : m×n and B : n×m over a commutative ring,
--   (AB)^(k+1) = A (BA)^k B                 (`pow-shift`)
--   tr ((AB)^(k+1)) = tr ((BA)^(k+1))        (`trace-pow-comm`)
-- and so tr q(AB) = tr q(BA) for every polynomial q without constant term
-- (`trace-poly-comm`). For Hermitian AB and BA these are the power sums of
-- the nonzero eigenvalues, which therefore agree; no spectral theory is
-- used here.
-- Provenance:
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/ZeroSide/RankTraceMult.lean, `trace_pow_succ_comm`
--   (generalization: arbitrary rectangular A, B over a commutative ring
--   instead of W and its conjugate transpose over ℝ or ℂ),
--   `sum_eval_eigenvalues_comm` (related result: the trace form
--   `trace-poly-comm`, without eigenvalues).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.TracePower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring
open import Matrix.Trace R using (tr; trace-mul-comm)

pow : ∀ {n} → ℕ → Matrix n n → Matrix n n
pow zero M = I
pow (suc k) M = M · pow k M

private
  infixr 2 _⟫_
  _⟫_ : ∀ {m n} {A B C : Matrix m n} → A ≋ B → B ≋ C → A ≋ C
  _⟫_ = ≋-trans

pow-shift : ∀ {m n} (A : Matrix m n) (B : Matrix n m) k → pow (suc k) (A · B) ≋ A · pow k (B · A) · B
pow-shift A B zero = ·-cong (≋-refl {A = A · B}) ≋-refl ⟫ ·-identityʳ (A · B) ⟫ ·-cong (≋-sym (·-identityʳ A)) (≋-refl {A = B})
pow-shift A B (suc k) =
  ·-cong (≋-refl {A = A · B}) (pow-shift A B k)                      -- AB · (A P B)
  ⟫ ·-assoc A B (A · pow k (B · A) · B)                               -- A · (B · (A P B))
  ⟫ ·-cong (≋-refl {A = A}) (≋-sym (·-assoc B (A · pow k (B · A)) B)) -- A · ((B · A P) · B)
  ⟫ ·-cong (≋-refl {A = A}) (·-cong (≋-sym (·-assoc B A (pow k (B · A)))) (≋-refl {A = B}))
  ⟫ ≋-sym (·-assoc A (B · A · pow k (B · A)) B)

private
  tr-cong : ∀ {n} {M N : Matrix n n} → M ≋ N → tr M ≈ tr N
  tr-cong e = sum-cong-≋ (λ i → e i i)

trace-pow-comm : ∀ {m n} (A : Matrix m n) (B : Matrix n m) k →
  tr (pow (suc k) (A · B)) ≈ tr (pow (suc k) (B · A))
trace-pow-comm A B k = begin
  tr (pow (suc k) (A · B))       ≈⟨ tr-cong (pow-shift A B k) ⟩
  tr (A · pow k (B · A) · B)     ≈⟨ tr-cong (·-assoc A (pow k (B · A)) B) ⟩
  tr (A · (pow k (B · A) · B))   ≈⟨ trace-mul-comm A (pow k (B · A) · B) ⟩
  tr (pow k (B · A) · B · A)     ≈⟨ tr-cong (·-assoc (pow k (B · A)) B A) ⟩
  tr (pow k (B · A) · (B · A))   ≈⟨ tr-cong (pow-comm k (B · A)) ⟩
  tr (pow (suc k) (B · A))       ∎
  where
  -- M^k · M = M · M^k.
  pow-comm : ∀ {n} k (M : Matrix n n) → pow k M · M ≋ M · pow k M
  pow-comm zero M = ·-identityˡ M ⟫ ≋-sym (·-identityʳ M)
  pow-comm (suc k) M = ·-assoc M (pow k M) M ⟫ ·-cong (≋-refl {A = M}) (pow-comm k M)

-- Σⱼ qⱼ tr(M^(k+j+1)) for qs = q₀ ∷ q₁ ∷ …; with k = 0 this is tr q(M) for
-- the polynomial q(X) = Σⱼ qⱼ X^(j+1) without constant term.
trace-poly-from : ∀ {n} → ℕ → List Carrier → Matrix n n → Carrier
trace-poly-from k [] M = 0#
trace-poly-from k (q ∷ qs) M = q * tr (pow (suc k) M) + trace-poly-from (suc k) qs M

trace-poly : ∀ {n} → List Carrier → Matrix n n → Carrier
trace-poly = trace-poly-from 0

trace-poly-from-comm : ∀ {m n} (A : Matrix m n) (B : Matrix n m) k qs →
  trace-poly-from k qs (A · B) ≈ trace-poly-from k qs (B · A)
trace-poly-from-comm A B k [] = refl
trace-poly-from-comm A B k (q ∷ qs) = +-cong (*-congˡ (trace-pow-comm A B k)) (trace-poly-from-comm A B (suc k) qs)

trace-poly-comm : ∀ {m n} (A : Matrix m n) (B : Matrix n m) qs →
  trace-poly qs (A · B) ≈ trace-poly qs (B · A)
trace-poly-comm A B = trace-poly-from-comm A B 0
