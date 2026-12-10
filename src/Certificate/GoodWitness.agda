{-# OPTIONS --safe --without-K #-}
-- Finding a point that passes several mean-square tests.
--
-- Points are Fin N; test j fails on the decidable set Aⱼ. Results:
--   * union count: #⋃ⱼAⱼ ≤ Σⱼ #Aⱼ (`count-any`);
--   * if #bad < N, a search returns a good point (`good-point`);
--   * hence if #Aⱼ ≤ kⱼ and Σⱼ kⱼ < N, some point passes every test
--     (`extract`);
--   * Markov counting in an ordered commutative ring: if g ≥ 0 and g ≥ a on
--     A, then a·#A ≤ Σ g (`markov-count`). With g = fⱼ², a = tⱼ² and
--     Σ fⱼ² ≤ Bⱼ, this gives tⱼ²·#Aⱼ ≤ Bⱼ, i.e. #Aⱼ ≤ Bⱼ/tⱼ²; no
--     independence between tests is needed.
-- Provenance: constructive finite counterpart of the mean-square selection
--   step `QH.meanSqK`, `QH.bad_share`, `QH.pairEx` in the original RH proof
--   (as described in the rh-lean-roadmap reading guide); not a port of the
--   prime-specific results. Related: Chebyshev/Markov counting.
module Certificate.GoodWitness where

import Algebra.Bundles
import Probability.Order

open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; +-mono-≤; ≤-refl; +-suc; n≤1+n; ≤-<-trans) renaming (≤-reflexive to ℕ≤-reflexive)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Data.Empty using (⊥-elim)

count : ∀ {N} → (Fin N → Bool) → ℕ
count {zero} A = 0
count {suc N} A with A zero
... | true = suc (count (λ c → A (suc c)))
... | false = count (λ c → A (suc c))

-- Σⱼ over Fin J, in ℕ.
total : ∀ {J} → (Fin J → ℕ) → ℕ
total {zero} k = 0
total {suc J} k = k zero + total (λ j → k (suc j))

any : ∀ {J} → (Fin J → Bool) → Bool
any {zero} a = false
any {suc J} a = a zero ∨ any (λ j → a (suc j))

private
  count-∨ : ∀ {N} (A B : Fin N → Bool) → count (λ c → A c ∨ B c) ≤ count A + count B
  count-∨ {zero} A B = z≤n
  count-∨ {suc N} A B with A zero | B zero
  ... | true | true = s≤s (≤-trans (count-∨ (λ c → A (suc c)) (λ c → B (suc c))) (+-mono-≤ ≤-refl (n≤1+n _)))
  ... | true | false = s≤s (count-∨ (λ c → A (suc c)) (λ c → B (suc c)))
  ... | false | true = ≤-trans (s≤s (count-∨ (λ c → A (suc c)) (λ c → B (suc c)))) (ℕ≤-reflexive (sym (+-suc _ _)))
  ... | false | false = count-∨ (λ c → A (suc c)) (λ c → B (suc c))

count-any : ∀ {J N} (A : Fin J → Fin N → Bool) → count (λ c → any (λ j → A j c)) ≤ total (λ j → count (A j))
count-any {zero} {N} A = ℕ≤-reflexive (count-false N)
  where
  count-false : ∀ N → count {N} (λ _ → false) ≡ 0
  count-false zero = refl
  count-false (suc N) = count-false N
count-any {suc J} A = ≤-trans (count-∨ (A zero) (λ c → any (λ j → A (suc j) c)))
  (+-mono-≤ ≤-refl (count-any (λ j → A (suc j))))

-- Fewer than N bad points: a good one exists.
good-point : ∀ {N} (bad : Fin N → Bool) → count bad < N → Σ (Fin N) (λ c → bad c ≡ false)
good-point {zero} bad ()
good-point {suc N} bad few with bad zero in eq
... | false = zero , eq
... | true with good-point (λ c → bad (suc c)) (s≤s⁻¹ few)
  where s≤s⁻¹ : ∀ {m n} → suc m ≤ suc n → m ≤ n
        s≤s⁻¹ (s≤s h) = h
...   | c , ok = suc c , ok

private
  ∨-false : ∀ x y → x ∨ y ≡ false → x ≡ false × y ≡ false
  ∨-false false y e = refl , e

  any-false : ∀ {J} (a : Fin J → Bool) → any a ≡ false → ∀ j → a j ≡ false
  any-false {suc J} a e zero = proj₁ (∨-false (a zero) _ e)
  any-false {suc J} a e (suc j) = any-false (λ j → a (suc j)) (proj₂ (∨-false (a zero) _ e)) j

  total-mono : ∀ {J} {k l : Fin J → ℕ} → (∀ j → k j ≤ l j) → total k ≤ total l
  total-mono {zero} h = z≤n
  total-mono {suc J} h = +-mono-≤ (h zero) (total-mono (λ j → h (suc j)))

extract : ∀ {J N} (A : Fin J → Fin N → Bool) (k : Fin J → ℕ) →
  (∀ j → count (A j) ≤ k j) → total k < N → Σ (Fin N) (λ c → ∀ j → A j c ≡ false)
extract A k bounds small with good-point (λ c → any (λ j → A j c))
  (≤-<-trans (≤-trans (count-any A) (total-mono bounds)) small)
... | c , ok = c , any-false (λ j → A j c) ok

------------------------------------------------------------------------
-- Markov counting in an ordered commutative ring

module Markov {c ℓ ℓ′} (R : Algebra.Bundles.CommutativeSemiring c ℓ)
  (O : Probability.Order.Ordered R ℓ′) where
  open Algebra.Bundles.CommutativeSemiring R hiding (zero; refl; sym)
  module S = Algebra.Bundles.CommutativeSemiring R
  open Probability.Order.Ordered O renaming (≤-trans to ≤R-trans; _≤_ to _≤R_)
  open import Algebra.Definitions.RawMonoid (Algebra.Bundles.CommutativeSemiring.+-rawMonoid R) using () renaming (_×_ to _·ℕ_)
  open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeSemiring.semiring R) using (sum)

  markov-count : ∀ {N} (g : Fin N → Carrier) (A : Fin N → Bool) a → (∀ i → 0# ≤R g i) →
    (∀ i → A i ≡ true → a ≤R g i) → count A ·ℕ a ≤R sum g
  markov-count {zero} g A a g≥0 big = ≤-reflexive S.refl
  markov-count {suc N} g A a g≥0 big with A zero in eq
  ... | true = +-mono (big zero eq) (markov-count (λ i → g (suc i)) (λ i → A (suc i)) a (λ i → g≥0 (suc i)) (λ i → big (suc i)))
  ... | false = ≤R-trans (≤-reflexive (S.sym (+-identityˡ _)))
      (+-mono (g≥0 zero) (markov-count (λ i → g (suc i)) (λ i → A (suc i)) a (λ i → g≥0 (suc i)) (λ i → big (suc i))))
