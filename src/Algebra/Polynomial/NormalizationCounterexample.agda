{-# OPTIONS --safe --without-K #-}
-- Rational reconstruction does not always give a connection polynomial.
--
-- Over any field, take m = X², a = X (the sequence (0, 1)) and k = 1. Every
-- admissible reconstruction r = s·m + t·a with deg r < 1 and deg t ≤ 1 has
-- t(0) = 0: the coefficient of X in t·a is t(0), and it must vanish in r.
-- So t cannot be normalised to t(0) = 1, although (r, t) = (0, X) is a
-- valid reconstruction. The sequence (0, 1) has no connection polynomial of
-- length 1 (`no-connection`); its minimal length is 2.
-- Hence `LinearRecurrence.from-result` needs the hypothesis t(0) ≠ 0, which
-- is not a property of the Euclidean run alone; `normalize` decides it.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.NormalizationCounterexample {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
import Ring.IntegerSolver polyRing as P
open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse 1≢0 using (Below; below; vanish; Result)
open import Algebra.Polynomial.LinearRecurrence isField _≟_ inverse 1≢0 using (xpow; coeff-xpow; Connection; gap; from-result)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (suc; s≤s; z≤n; _≤_; _∸_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.List.Base using (_∷_; [])
open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

-- The sequence (0, 1) as a polynomial.
seq : Poly
seq = 0# ∷ 1# ∷ []

private
  *-one : ∀ t → t *ₚ const 1# ≈ₚ t
  *-one t = P.solve 1 (λ t → t P.:* P.con (+ 1) P.:= t) ≈-refl t

  -- The coefficient of X in t·X is t(0).
  coeff₁ : ∀ t → coeff (t *ₚ seq) 1 ≡ coeff t 0
  coeff₁ t = trans (at (*-shift t (const 1#)) 1) (at (*-one t) 0)

-- Every reconstruction with m = X², a = X, k = 1 has t(0) = 0.
t₀-vanishes : (R : Result (xpow 2) seq 2 1) → coeff (Result.t R) 0 ≡ 0#
t₀-vanishes R = trans (sym (coeff₁ t)) (trans (sym (+-identityˡ′ _)) (trans (cong (_+ coeff (t *ₚ seq) 1) (sym (coeff-xpow 2 s 1 (s≤s (s≤s z≤n)))))
  (trans (sym (coeff-+ (s *ₚ xpow 2) (t *ₚ seq) 1)) (trans (sym (at (Result.equation R) 1)) (vanish (Result.r-small R) 1 (s≤s z≤n))))))
  where
  t = Result.t R
  s = Result.s R
  +-identityˡ′ : ∀ x → 0# + x ≡ x
  +-identityˡ′ x = CommutativeRing.+-identityˡ Ring x

-- The sequence (0, 1) has no connection polynomial of length 1.
no-connection : ∀ c → Connection 1 2 seq c → ⊥
no-connection c C = 1≢0 (trans (sym (Connection.constant C)) (trans (sym (coeff₁ c)) (gap C 1 (s≤s z≤n) (s≤s (s≤s z≤n)))))

-- The dichotomy for a Euclidean run on (X^N, a) with k ≤ N − k: either t
-- normalises to a connection polynomial of length N − k, or t(0) = 0.
normalize : ∀ {N k a} → k ℕ.+ k ≤ N → (R : Result (xpow N) a N k) →
  (Σ Poly λ c → Connection (N ∸ k) N a c) ⊎ coeff (Result.t R) 0 ≡ 0#
normalize {N} {k} {a} 2k R = go (coeff (Result.t R) 0 ≟ 0#)
  where
  go : _ → _
  go (yes z) = inj₂ z
  go (no nz) = inj₁ (from-result 2k R nz)
