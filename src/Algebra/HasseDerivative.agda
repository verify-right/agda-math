{-# OPTIONS --safe --without-K #-}
-- Ordinary and Hasse derivatives of coefficient sequences.
--
-- A power series (or polynomial) over a semiring is its coefficient
-- sequence c : ℕ → R. The derivative is (Dc)(k) = (k + 1)·c(k + 1), and
-- the n-th Hasse derivative is (Hₙc)(k) = C(k + n, n)·c(k + n). Then
--   (Dⁿc)(k) = (k + 1)(k + 2)⋯(k + n)·c(k + n)     (`derivative-power`),
--   Dⁿ = n!·Hₙ                                    (`factorial-hasse`),
--   (Dⁿc)(0) = n!·c(n)                            (`derivative-at-zero`).
-- The proofs use only natural-number multiples, never division by n!, so
-- they hold in every characteristic; in characteristic p, Dᵖ = 0 while Hₚ
-- is not. The key identity is absorption, (n + 1)·C(m + 1, n + 1) =
-- (m + 1)·C(m, n) (`absorption`).
-- Provenance: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/Algebra/Polynomial/HasseDeriv.lean,
--   `Polynomial.factorial_smul_hasseDeriv`, `Polynomial.hasseDeriv_coeff`
--   (counterpart on coefficient sequences); Mathlib/Data/Nat/Choose/Basic.lean,
--   `Nat.add_one_mul_choose_eq` (absorption). Used for the jets
--   `New.jet` of lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/IntegralPowerSeries.lean.
open import Algebra.Bundles using (Semiring)
module Algebra.HasseDerivative {c ℓ} (R : Semiring c ℓ) where

open Semiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _!)
import Data.Nat.Properties as NP
open NP using (+-suc)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_; ×-assocˡ; ×-congˡ; ×-congʳ; ×-homo-1)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

-- Binomial coefficients by Pascal's rule.
choose : ℕ → ℕ → ℕ
choose zero zero = 1
choose zero (suc k) = 0
choose (suc n) zero = 1
choose (suc n) (suc k) = choose n k ℕ.+ choose n (suc k)

private
  choose-zero : ∀ n → choose n 0 ≡ 1
  choose-zero zero = P.refl
  choose-zero (suc n) = P.refl

  choose-one : ∀ m → choose m 1 ≡ m
  choose-one zero = P.refl
  choose-one (suc m) = P.cong₂ ℕ._+_ (choose-zero m) (choose-one m)

  choose-over : ∀ m k → choose m (suc (m ℕ.+ k)) ≡ 0
  choose-over zero k = P.refl
  choose-over (suc m) k = P.trans (P.cong₂ ℕ._+_ (choose-over m k) (P.trans (P.cong (λ t → choose m (suc t)) (P.sym (+-suc m k))) (choose-over m (suc k)))) P.refl

  choose-self : ∀ n → choose n n ≡ 1
  choose-self zero = P.refl
  choose-self (suc n) = P.trans (P.cong (ℕ._+ choose n (suc n)) (choose-self n))
    (P.cong suc (P.trans (P.cong (λ t → choose n (suc t)) (P.sym (NP.+-identityʳ n))) (choose-over n 0)))

-- (n + 1)·C(m + 1, n + 1) = (m + 1)·C(m, n).
absorption : ∀ m n → suc n ℕ.* choose (suc m) (suc n) ≡ suc m ℕ.* choose m n
absorption zero zero = P.refl
absorption zero (suc n) = NP.*-zeroʳ (suc (suc n))
absorption (suc m) zero = P.trans (NP.*-identityˡ _) (P.trans (P.cong suc (choose-one (suc m))) (P.sym (NP.*-identityʳ _)))
absorption (suc m) (suc n) = begin
  suc (suc n) ℕ.* (choose (suc m) (suc n) ℕ.+ choose (suc m) (suc (suc n)))
    ≡⟨ lemma n (choose (suc m) (suc n)) (choose (suc m) (suc (suc n))) ⟩
  suc n ℕ.* choose (suc m) (suc n) ℕ.+ choose (suc m) (suc n) ℕ.+ suc (suc n) ℕ.* choose (suc m) (suc (suc n))
    ≡⟨ P.cong₂ (λ a b → a ℕ.+ choose (suc m) (suc n) ℕ.+ b) (absorption m n) (absorption m (suc n)) ⟩
  suc m ℕ.* choose m n ℕ.+ choose (suc m) (suc n) ℕ.+ suc m ℕ.* choose m (suc n)
    ≡⟨ lemma₂ m (choose m n) (choose m (suc n)) (choose (suc m) (suc n)) ⟩
  suc m ℕ.* (choose m n ℕ.+ choose m (suc n)) ℕ.+ choose (suc m) (suc n)
    ≡⟨⟩
  suc m ℕ.* choose (suc m) (suc n) ℕ.+ choose (suc m) (suc n)
    ≡⟨ NP.+-comm (suc m ℕ.* choose (suc m) (suc n)) _ ⟩
  suc (suc m) ℕ.* choose (suc m) (suc n) ∎
  where
  open P.≡-Reasoning
  lemma : ∀ n a b → suc (suc n) ℕ.* (a ℕ.+ b) ≡ suc n ℕ.* a ℕ.+ a ℕ.+ suc (suc n) ℕ.* b
  lemma = solve-∀
  lemma₂ : ∀ m a b c → suc m ℕ.* a ℕ.+ c ℕ.+ suc m ℕ.* b ≡ suc m ℕ.* (a ℕ.+ b) ℕ.+ c
  lemma₂ = solve-∀

-- (k + 1)(k + 2)⋯(k + n).
rising : ℕ → ℕ → ℕ
rising k zero = 1
rising k (suc n) = rising k n ℕ.* suc (k ℕ.+ n)

rising-factorial : ∀ k n → rising k n ≡ n ! ℕ.* choose (k ℕ.+ n) n
rising-factorial k zero = P.sym (P.trans (NP.+-identityʳ _) (choose-zero (k ℕ.+ 0)))
rising-factorial k (suc n) = begin
  rising k n ℕ.* suc (k ℕ.+ n)                         ≡⟨ P.cong (ℕ._* suc (k ℕ.+ n)) (rising-factorial k n) ⟩
  n ! ℕ.* choose (k ℕ.+ n) n ℕ.* suc (k ℕ.+ n)        ≡⟨ lemma (n !) (choose (k ℕ.+ n) n) (suc (k ℕ.+ n)) ⟩
  n ! ℕ.* (suc (k ℕ.+ n) ℕ.* choose (k ℕ.+ n) n)      ≡⟨ P.cong (n ! ℕ.*_) (P.sym (absorption (k ℕ.+ n) n)) ⟩
  n ! ℕ.* (suc n ℕ.* choose (suc (k ℕ.+ n)) (suc n))  ≡⟨ lemma₂ (n !) (suc n) _ ⟩
  suc n ! ℕ.* choose (suc (k ℕ.+ n)) (suc n)          ≡⟨ P.cong (λ t → suc n ! ℕ.* choose t (suc n)) (P.sym (+-suc k n)) ⟩
  suc n ! ℕ.* choose (k ℕ.+ suc n) (suc n)            ∎
  where
  open P.≡-Reasoning
  lemma : ∀ a b c → a ℕ.* b ℕ.* c ≡ a ℕ.* (c ℕ.* b)
  lemma = solve-∀
  lemma₂ : ∀ a b c → a ℕ.* (b ℕ.* c) ≡ b ℕ.* a ℕ.* c
  lemma₂ = solve-∀

------------------------------------------------------------------------
-- Derivatives of coefficient sequences

D : (ℕ → Carrier) → ℕ → Carrier
D c k = suc k × c (suc k)

-- Dⁿ, applied innermost first.
Dⁿ : ℕ → (ℕ → Carrier) → ℕ → Carrier
Dⁿ zero c = c
Dⁿ (suc n) c = Dⁿ n (D c)

hasse : ℕ → (ℕ → Carrier) → ℕ → Carrier
hasse n c k = choose (k ℕ.+ n) n × c (k ℕ.+ n)

derivative-power : ∀ n c k → Dⁿ n c k ≈ rising k n × c (k ℕ.+ n)
derivative-power zero c k = sym (trans (×-homo-1 _) (reflexive (P.cong c (NP.+-identityʳ k))))
derivative-power (suc n) c k = trans (derivative-power n (D c) k)
  (trans (×-assocˡ _ (rising k n) (suc (k ℕ.+ n))) (reflexive (P.cong (λ t → rising k (suc n) × c t) (P.sym (+-suc k n)))))

factorial-hasse : ∀ n c k → Dⁿ n c k ≈ (n !) × hasse n c k
factorial-hasse n c k = trans (derivative-power n c k)
  (trans (×-congˡ (rising-factorial k n)) (sym (×-assocˡ _ (n !) (choose (k ℕ.+ n) n))))

derivative-at-zero : ∀ n c → Dⁿ n c 0 ≈ (n !) × c n
derivative-at-zero n c = trans (factorial-hasse n c 0) (×-congʳ (n !) (trans (×-congˡ (choose-self n)) (×-homo-1 _)))
