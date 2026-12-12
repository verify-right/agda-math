{-# OPTIONS --safe --without-K #-}
-- The dimension of the binary Reed–Muller code RM(r, m).
--
-- The Plotkin construction of `Codes.ReedMuller` multiplies code sizes:
-- RM(r+1, m+1) = {u ++ (u ⊕ v)} with u ∈ RM(r+1, m), v ∈ RM(r, m), so the
-- dimension satisfies
--   dim(0, m) = 1,  dim(r+1, 0) = 1,  dim(r+1, m+1) = dim(r+1, m) + dim(r, m)
-- (`dim`). Its closed form is dim(r, m) = Σ_{i ≤ r} C(m, i)
-- (`dim-binomial`), by Pascal's rule (`pascal-partial`).
-- Not yet proved here: that RM(r, m) has exactly 2^dim(r, m) words.
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes,
-- Ch. 13 §3, Theorem 3 (dimension Σ_{i ≤ r} C(m, i)).
module Codes.ReedMullerDimension where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Combinatorics using (_C_; nC1≡n; nCk+nC[k+1]≡[n+1]C[k+1])
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)

dim : ℕ → ℕ → ℕ
dim zero m = 1
dim (suc r) zero = 1
dim (suc r) (suc m) = dim (suc r) m + dim r m

-- Σ_{i ≤ r} C(m, i).
partial : ℕ → ℕ → ℕ
partial m zero = 1
partial m (suc r) = partial m r + m C suc r

-- Σ_{i ≤ r+1} C(m+1, i) = Σ_{i ≤ r+1} C(m, i) + Σ_{i ≤ r} C(m, i).
pascal-partial : ∀ m r → partial (suc m) (suc r) ≡ partial m (suc r) + partial m r
pascal-partial m zero = trans (cong (1 +_) (sym (nCk+nC[k+1]≡[n+1]C[k+1] m 0))) (shuffle₀ (m C 1))
  where
  shuffle₀ : ∀ c → 1 + (1 + c) ≡ (1 + c) + 1
  shuffle₀ = solve-∀
pascal-partial m (suc r) = begin
  partial (suc m) (suc r) + suc m C suc (suc r)
    ≡⟨ cong₂ _+_ (pascal-partial m r) (sym (nCk+nC[k+1]≡[n+1]C[k+1] m (suc r))) ⟩
  (partial m (suc r) + partial m r) + (m C suc r + m C suc (suc r))
    ≡⟨ shuffle (partial m r) (m C suc r) (m C suc (suc r)) ⟩
  (partial m (suc r) + m C suc (suc r)) + (partial m r + m C suc r) ∎
  where
  open ≡-Reasoning
  shuffle : ∀ p a b → (p + a + p) + (a + b) ≡ (p + a + b) + (p + a)
  shuffle = solve-∀

dim-binomial : ∀ r m → dim r m ≡ partial m r
dim-binomial zero m = refl
dim-binomial (suc r) zero = sym (zero-tail (suc r))
  where
  zero-tail : ∀ r → partial 0 r ≡ 1
  zero-tail zero = refl
  zero-tail (suc r) = cong (_+ (0 C suc r)) (zero-tail r)
dim-binomial (suc r) (suc m) = trans (cong₂ _+_ (dim-binomial (suc r) m) (dim-binomial r m)) (sym (pascal-partial m r))

-- RM(1, 3) (extended Hamming [8, 4]) and RM(2, 4) ([16, 11]).
_ : dim 1 3 ≡ 4
_ = refl

_ : dim 2 4 ≡ 11
_ = refl
