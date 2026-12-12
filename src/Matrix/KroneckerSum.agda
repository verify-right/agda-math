{-# OPTIONS --safe --without-K #-}
-- The Kronecker sum N ⊕ M = N ⊗ I + I ⊗ M and its nilpotency.
--
-- Over a commutative semiring, N ⊗ I and I ⊗ M commute: by the mixed
-- product both products equal N ⊗ M (`commute`). Powers act factorwise,
-- (N ⊗ I)^k = N^k ⊗ I and (I ⊗ M)^k = I ⊗ M^k (`power-left`,
-- `power-right`). Hence N^a = 0 and M^b = 0 (a, b ≥ 1) give
-- (N ⊕ M)^(a+b−1) = 0 (`nilpotent`), an instance of
-- `Algebra.CommutingNilpotent.sum-nilpotent` in the matrix semiring.
-- Constructive counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/IteratedPeriods/PolarizedTensorAlgebra.lean,
--   `commute_kroneckerSum`, `isNilpotent_kroneckerSum` (Fin-indexed matrices,
--   explicit exponent).
-- Reference: R. A. Horn and C. R. Johnson, Topics in Matrix Analysis,
--   Cambridge University Press, 1991, §4.4 (Kronecker sums).
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.KroneckerSum {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (semiring; zeroˡ; zeroʳ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Matrix.Kronecker R
open import Matrix.Semiring semiring using (_⊞_) renaming (semiring to Mat)
open import Algebra.CommutingNilpotent using (sum-nilpotent)
import Algebra.Properties.Semiring.Exp as Exp

module Power (n : ℕ) = Exp (Mat n)
open Power using (_^_)

infixl 6 _⊕_
_⊕_ : ∀ {m p} → Matrix m m → Matrix p p → Matrix (m ℕ.* p) (m ℕ.* p)
_⊕_ {m} {p} N M = N ⊗ I {p} ⊞ I {m} ⊗ M

O-⊗ : ∀ {m n p q} (B : Matrix p q) → O {m} {n} ⊗ B ≋ O
O-⊗ B x y = zeroˡ _

⊗-O : ∀ {m n p q} (A : Matrix m n) → A ⊗ O {p} {q} ≋ O
⊗-O A x y = zeroʳ _

commute : ∀ {m p} (N : Matrix m m) (M : Matrix p p) → (N ⊗ I {p}) · (I {m} ⊗ M) ≋ (I {m} ⊗ M) · (N ⊗ I {p})
commute {m} {p} N M = ≋-trans (mixed-product N (I {p}) (I {m}) M) (≋-trans (⊗-cong (·-identityʳ N) (·-identityˡ M))
  (≋-sym (≋-trans (mixed-product (I {m}) M N (I {p})) (⊗-cong (·-identityˡ N) (·-identityʳ M)))))

power-left : ∀ {m p} (N : Matrix m m) k → _^_ (m ℕ.* p) (N ⊗ I {p}) k ≋ _^_ m N k ⊗ I {p}
power-left {m} {p} N zero = ≋-sym (identity {m} {p})
power-left {m} {p} N (suc k) = ≋-trans step₁ (≋-trans step₂ step₃)
  where
  P = _^_ m N k
  step₁ : (N ⊗ I {p}) · _^_ (m ℕ.* p) (N ⊗ I {p}) k ≋ (N ⊗ I {p}) · (P ⊗ I {p})
  step₁ = ·-cong (≋-refl {A = N ⊗ I {p}}) (power-left {p = p} N k)
  step₂ : (N ⊗ I {p}) · (P ⊗ I {p}) ≋ (N · P) ⊗ (I {p} · I {p})
  step₂ = mixed-product N (I {p}) P (I {p})
  step₃ : (N · P) ⊗ (I {p} · I {p}) ≋ (N · P) ⊗ I {p}
  step₃ = ⊗-cong (≋-refl {A = N · P}) (·-identityˡ (I {p}))

power-right : ∀ {m p} (M : Matrix p p) k → _^_ (m ℕ.* p) (I {m} ⊗ M) k ≋ I {m} ⊗ _^_ p M k
power-right {m} {p} M zero = ≋-sym (identity {m} {p})
power-right {m} {p} M (suc k) = ≋-trans step₁ (≋-trans step₂ step₃)
  where
  P = _^_ p M k
  step₁ : (I {m} ⊗ M) · _^_ (m ℕ.* p) (I {m} ⊗ M) k ≋ (I {m} ⊗ M) · (I {m} ⊗ P)
  step₁ = ·-cong (≋-refl {A = I {m} ⊗ M}) (power-right {m} M k)
  step₂ : (I {m} ⊗ M) · (I {m} ⊗ P) ≋ (I {m} · I {m}) ⊗ (M · P)
  step₂ = mixed-product (I {m}) M (I {m}) P
  step₃ : (I {m} · I {m}) ⊗ (M · P) ≋ I {m} ⊗ (M · P)
  step₃ = ⊗-cong (·-identityˡ (I {m})) (≋-refl {A = M · P})

nilpotent : ∀ {m p j k} (N : Matrix m m) (M : Matrix p p) →
  _^_ m N (suc j) ≋ O → _^_ p M (suc k) ≋ O → _^_ (m ℕ.* p) (N ⊕ M) (suc (j ℕ.+ k)) ≋ O
nilpotent {m} {p} {j} {k} N M hN hM = sum-nilpotent (Mat (m ℕ.* p)) {j = j} {k} (commute N M)
  (≋-trans (power-left {p = p} N (suc j)) (≋-trans (⊗-cong hN (≋-refl {A = I {p}})) (O-⊗ {m} {m} (I {p}))))
  (≋-trans (power-right {m} M (suc k)) (≋-trans (⊗-cong (≋-refl {A = I {m}}) hM) (⊗-O {p = p} {p} (I {m}))))
