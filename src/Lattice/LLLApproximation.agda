{-# OPTIONS --safe --without-K #-}
-- The LLL approximation factor.
--
-- For an LLL-reduced basis b₀, …, b_k (δ = 3/4) and any nonzero integer
-- combination v,
--   ‖b₀‖² ≤ 2ᵏ · ‖v‖²                                      (`approximation`),
-- so ‖b₀‖² ≤ 2^(dim − 1) · λ₁(L)². Proof: ‖b₀‖² = ‖b*₀‖² (`first-norm`),
-- ‖b*₀‖² ≤ 2ʲ‖b*ⱼ‖² (`Lattice.LLLBounds.first-vector-bound`),
-- ‖b*ⱼ‖² ≤ ‖v‖² for the last nonzero coefficient j
-- (`Lattice.ShortestVector.integer-lower-bound`), and 2ʲ ≤ 2ᵏ.
-- Reference: Lenstra, Lenstra, Lovász, Math. Ann. 261 (1982),
-- Proposition 1.11.
module Lattice.LLLApproximation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; _/_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_)
open import Data.Fin.Base using (inject₁)
open import Lattice.Rational using (gram-schmidt; embed; ⟨_,_⟩; division; dot; self-nonneg; module Orthogonalize; snoc-old; snoc-new)
open import Lattice.LLL using (IsLLL; norm²)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ZP
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Lattice.LLLBounds using (first-vector-bound; pow2)
open import Lattice.ShortestVector using (combination; integer-lower-bound)
open import Algebra.IntegerRational using (ι)

-- ⟨b*₀, w⟩ = ⟨b₀, w⟩: the first Gram–Schmidt vector is b₀.
first : ∀ {k n} (b : Fin (suc k) → Fin n → ℚ) w → ⟨ gram-schmidt b zero , w ⟩ ≡ ⟨ b zero , w ⟩
first {zero} {n} b w = E.subst (λ t → ⟨ t , w ⟩ ≡ ⟨ b zero , w ⟩) (E.sym (snoc-new star r))
  (Orthogonalize.reduce-preserves division (dot n) star (b zero) w (λ ()))
  where
  star = gram-schmidt (λ i → b (inject₁ i))
  r = Orthogonalize.reduce division (dot n) star (b zero)
first {suc k} b w = E.subst (λ t → ⟨ t , w ⟩ ≡ ⟨ b zero , w ⟩) (E.sym (snoc-old star (Orthogonalize.reduce division (dot _) star (b (fromℕ (suc k)))) zero)) (first (λ i → b (inject₁ i)) w)
  where star = gram-schmidt (λ i → b (inject₁ i))

first-norm : ∀ {k n} (b : Fin (suc k) → Fin n → ℚ) → ⟨ gram-schmidt b zero , gram-schmidt b zero ⟩ ≡ ⟨ b zero , b zero ⟩
first-norm {n = n} b = E.trans (first b (gram-schmidt b zero)) (E.trans (Form.symmetric (dot n) (b zero) _) (first b (b zero)))
  where open import Lattice.Rational using (module Form)

private
  pow2-nonneg : ∀ m → 0ℚ ≤ pow2 m
  pow2-nonneg zero = QP.nonNegative⁻¹ 1ℚ
  pow2-nonneg (suc m) = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (ℤ.+ 2 / 1) (pow2 m) {{ℚ.nonNegative (pow2-nonneg m)}}}}

  pow2-step : ∀ m → pow2 m ≤ pow2 (suc m)
  pow2-step m = E.subst (_≤ pow2 (suc m)) (QP.*-identityˡ (pow2 m))
    (QP.*-monoʳ-≤-nonNeg (pow2 m) {{ℚ.nonNegative (pow2-nonneg m)}} (QP.≤-trans (QP.≤-reflexive E.refl) (from-yes (1ℚ QP.≤? (ℤ.+ 2 / 1)))))
    where open import Relation.Nullary.Decidable using (from-yes)

  pow2-mono : ∀ {a b} → a ℕ.≤ b → pow2 a ≤ pow2 b
  pow2-mono {zero} {zero} _ = QP.≤-refl
  pow2-mono {zero} {suc b} _ = QP.≤-trans (pow2-mono {zero} {b} ℕ.z≤n) (pow2-step b)
  pow2-mono {suc a} {suc b} (ℕ.s≤s le) = QP.*-monoˡ-≤-nonNeg (ℤ.+ 2 / 1) (pow2-mono le)

-- ‖b₀‖² ≤ 2ᵏ‖v‖² for every nonzero integer combination v of an LLL basis.
approximation : ∀ {k n} (B : Matrix (suc k) n) → IsLLL B → (c : Fin (suc k) → ℤ) → (Σ (Fin (suc k)) λ i → c i ≢ ℤ.0ℤ) →
  ⟨ embed B zero , embed B zero ⟩ ≤ pow2 k * ⟨ combination (embed B) (λ i → ι (c i)) , combination (embed B) (λ i → ι (c i)) ⟩
approximation {k} B lll c nz = finish (integer-lower-bound (embed B) c nz)
  where
  V = ⟨ combination (embed B) (λ i → ι (c i)) , combination (embed B) (λ i → ι (c i)) ⟩
  finish : (Σ (Fin (suc k)) λ j → norm² B j ≤ V) → ⟨ embed B zero , embed B zero ⟩ ≤ pow2 k * V
  finish (j , le) = begin
    ⟨ embed B zero , embed B zero ⟩ ≡⟨ E.sym (first-norm (embed B)) ⟩
    norm² B zero ≤⟨ first-vector-bound B lll j ⟩
    pow2 (toℕ j) * norm² B j ≤⟨ QP.*-monoˡ-≤-nonNeg (pow2 (toℕ j)) {{ℚ.nonNegative (pow2-nonneg (toℕ j))}} le ⟩
    pow2 (toℕ j) * V ≤⟨ QP.*-monoʳ-≤-nonNeg V {{ℚ.nonNegative (self-nonneg (combination (embed B) (λ i → ι (c i))))}} (pow2-mono (Data.Nat.Properties.≤-pred (toℕ<n j))) ⟩
    pow2 k * V ∎
    where open QP.≤-Reasoning; import Data.Nat.Properties
