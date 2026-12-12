{-# OPTIONS --safe --without-K #-}
-- Coefficients of Hasse derivatives.
--
-- For coefficient vectors p (p₀ + p₁X + ⋯) and `Polynomial.Hasse.hasse`,
--   coeff (D⁽ᵏ⁾ p) i ≈ C(i + k, k) · coeff p (i + k)          (`hasse-coeff`),
-- where `coeff` reads coefficients, 0 past the end. Proof: induction on
-- k and p; the recursion of `hasse` adds two shifted copies, and the
-- binomial factors combine by Pascal's rule.
-- Reference: Hasse, "Theorie der höheren Differentiale in einem
-- algebraischen Funktionenkörper" (1936); TauCeti
-- `FieldTheory/Finite/Polynomial.lean` uses the same coefficient formula
-- (Mathlib `Polynomial.hasseDeriv_coeff`).
open import Algebra.Bundles using (CommutativeSemiring)
module Algebra.HasseCoefficient {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1]; nCn≡1)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-congˡ; ×-congʳ; ×-homo-+)
open import Polynomial.Hasse R using (hasse; _⊕_)
open import Relation.Binary.Reasoning.Setoid setoid

coeff : ∀ {n} → Vec Carrier n → ℕ → Carrier
coeff [] i = 0#
coeff (c ∷ q) zero = c
coeff (c ∷ q) (suc i) = coeff q i

private
  ×-zero : ∀ m → m × 0# ≈ 0#
  ×-zero zero = refl
  ×-zero (suc m) = trans (+-identityˡ _) (×-zero m)

  ×-one : ∀ x → 1 × x ≈ x
  ×-one x = +-identityʳ x

coeff-⊕ : ∀ {n} (u v : Vec Carrier n) i → coeff (u ⊕ v) i ≈ coeff u i + coeff v i
coeff-⊕ [] [] i = sym (+-identityˡ 0#)
coeff-⊕ (a ∷ u) (b ∷ v) zero = refl
coeff-⊕ (a ∷ u) (b ∷ v) (suc i) = coeff-⊕ u v i

coeff-snoc : ∀ {n} (u : Vec Carrier n) i → coeff (u ∷ʳ 0#) i ≈ coeff u i
coeff-snoc [] zero = refl
coeff-snoc [] (suc i) = refl
coeff-snoc (a ∷ u) zero = refl
coeff-snoc (a ∷ u) (suc i) = coeff-snoc u i

hasse-coeff : ∀ k {n} (p : Vec Carrier n) i → coeff (hasse k p) i ≈ ((i ℕ.+ k) C k) × coeff p (i ℕ.+ k)
hasse-coeff zero p i = begin
  coeff p i ≈⟨ sym (×-one _) ⟩
  1 × coeff p i ≈⟨ ×-congˡ (P.sym (P.cong (_C 0) (ℕP.+-identityʳ i))) ⟩
  ((i ℕ.+ 0) C 0) × coeff p i ≈⟨ ×-congʳ ((i ℕ.+ 0) C 0) (reflexive (P.cong (coeff p) (P.sym (ℕP.+-identityʳ i)))) ⟩
  ((i ℕ.+ 0) C 0) × coeff p (i ℕ.+ 0) ∎
hasse-coeff (suc k) [] i = sym (×-zero ((i ℕ.+ suc k) C suc k))
hasse-coeff (suc k) (c ∷ q) zero = begin
  coeff ((0# ∷ hasse (suc k) q) ⊕ (hasse k q ∷ʳ 0#)) 0 ≈⟨ coeff-⊕ (0# ∷ hasse (suc k) q) (hasse k q ∷ʳ 0#) 0 ⟩
  0# + coeff (hasse k q ∷ʳ 0#) 0 ≈⟨ trans (+-identityˡ _) (coeff-snoc (hasse k q) 0) ⟩
  coeff (hasse k q) 0 ≈⟨ hasse-coeff k q 0 ⟩
  (k C k) × coeff q k ≈⟨ ×-congˡ (P.trans (nCn≡1 k) (P.sym (nCn≡1 (suc k)))) ⟩
  (suc k C suc k) × coeff q k ∎
hasse-coeff (suc k) (c ∷ q) (suc j) = begin
  coeff ((0# ∷ hasse (suc k) q) ⊕ (hasse k q ∷ʳ 0#)) (suc j) ≈⟨ coeff-⊕ (0# ∷ hasse (suc k) q) (hasse k q ∷ʳ 0#) (suc j) ⟩
  coeff (hasse (suc k) q) j + coeff (hasse k q ∷ʳ 0#) (suc j) ≈⟨ +-congˡ (coeff-snoc (hasse k q) (suc j)) ⟩
  coeff (hasse (suc k) q) j + coeff (hasse k q) (suc j) ≈⟨ +-cong (hasse-coeff (suc k) q j) (hasse-coeff k q (suc j)) ⟩
  (m C suc k) × coeff q m + ((suc j ℕ.+ k) C k) × coeff q (suc j ℕ.+ k)
    ≈⟨ +-congˡ (reflexive (P.cong (λ t → (t C k) × coeff q t) shift)) ⟩
  (m C suc k) × coeff q m + (m C k) × coeff q m ≈⟨ +-comm _ _ ⟩
  (m C k) × coeff q m + (m C suc k) × coeff q m ≈⟨ sym (×-homo-+ (coeff q m) (m C k) (m C suc k)) ⟩
  ((m C k) ℕ.+ (m C suc k)) × coeff q m ≈⟨ ×-congˡ (nCk+nC[k+1]≡[n+1]C[k+1] m k) ⟩
  (suc m C suc k) × coeff q m ∎
  where
  m = j ℕ.+ suc k
  shift : suc j ℕ.+ k ≡ m
  shift = P.sym (ℕP.+-suc j k)

-- Xⁿ as a coefficient vector of length n + 1.
monomial : ∀ n → Vec Carrier (suc n)
monomial zero = 1# ∷ []
monomial (suc n) = 0# ∷ monomial n

coeff-monomial : ∀ n j → j ≡ n ⊎ coeff (monomial n) j ≈ 0#
coeff-monomial zero zero = inj₁ P.refl
coeff-monomial zero (suc j) = inj₂ refl
coeff-monomial (suc n) zero = inj₂ refl
coeff-monomial (suc n) (suc j) with coeff-monomial n j
... | inj₁ e = inj₁ (P.cong suc e)
... | inj₂ z = inj₂ z

coeff-monomial-top : ∀ n → coeff (monomial n) n ≈ 1#
coeff-monomial-top zero = refl
coeff-monomial-top (suc n) = coeff-monomial-top n

-- In characteristic p, D⁽ᵏ⁾(X^N) = 0 for 0 < k < N whenever p ∣ C(N, k):
-- N = p prime (`Algebra.Frobenius.prime-divides`) or N = pᵉ
-- (`NumberTheory.PrimePowerBinomial.prime-power-divides`).
module Characteristic {p} (char : p × 1# ≈ 0#) {N}
  (divides : ∀ k → 0 ℕ.< k → k ℕ.< N → Σ ℕ λ t → N C k ≡ t ℕ.* p) where

  open import Algebra.Properties.Semiring.Mult semiring using (×-assocˡ)

  -- Generic step: given which case the coefficient of X^(i+k) is in.
  private
    vanish : ∀ k i → (Σ ℕ λ t → N C k ≡ t ℕ.* p) → (i ℕ.+ k ≡ N ⊎ coeff (monomial N) (i ℕ.+ k) ≈ 0#) →
      ((i ℕ.+ k) C k) × coeff (monomial N) (i ℕ.+ k) ≈ 0#
    vanish k i _ (inj₂ z) = trans (×-congʳ ((i ℕ.+ k) C k) z) (×-zero ((i ℕ.+ k) C k))
    vanish k i (t , d) (inj₁ e) = begin
      ((i ℕ.+ k) C k) × coeff (monomial N) (i ℕ.+ k) ≈⟨ reflexive (P.cong (λ n → (n C k) × coeff (monomial N) n) e) ⟩
      (N C k) × coeff (monomial N) N ≈⟨ ×-congʳ (N C k) (coeff-monomial-top N) ⟩
      (N C k) × 1# ≈⟨ ×-congˡ d ⟩
      (t ℕ.* p) × 1# ≈⟨ sym (×-assocˡ 1# t p) ⟩
      t × (p × 1#) ≈⟨ ×-congʳ t char ⟩
      t × 0# ≈⟨ ×-zero t ⟩
      0# ∎

  hasse-power : ∀ k → 0 ℕ.< k → k ℕ.< N → ∀ i → coeff (hasse k (monomial N)) i ≈ 0#
  hasse-power k 0<k k<p i = trans (hasse-coeff k (monomial N) i) (vanish k i (divides k 0<k k<p) (coeff-monomial N (i ℕ.+ k)))
