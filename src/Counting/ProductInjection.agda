{-# OPTIONS --safe --without-K #-}
-- Counting through an injection out of a product of subsets.
--
-- If h maps P × Q into R and is injective on P × Q, then
-- |P|·|Q| ≤ |R| (`product-injection`). Pairs are encoded in Fin (n·n′)
-- by `combine` (`Counting.Finite.sum-combine` gives |P × Q| = |P|·|Q|),
-- and `Counting.SubsetInjection.subset-injection` gives the bound.
module Counting.ProductInjection where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; combine; remQuot)
import Data.Fin.Base as F
open import Data.Fin.Properties using (combine-injective; remQuot-combine; combine-remQuot)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; uncurry)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Counting.FreeOrbits using ([_])
open import Counting.SubsetInjection using (subset-injection)
open import Counting.Finite using (sum-combine)

Subset : ℕ → Set
Subset n = Fin n → Bool

size : ∀ {n} → Subset n → ℕ
size P = sum (λ x → [ P x ])

∧-split : ∀ {x y} → x ∧ y ≡ true → x ≡ true × y ≡ true
∧-split {true} {true} _ = refl , refl

[∧] : ∀ x y → [ x ∧ y ] ≡ [ x ] * [ y ]
[∧] false y = refl
[∧] true y = sym (ℕP.+-identityʳ [ y ])

-- Constants factor out of finite sums.
module _ where
  sum-scaleˡ : ∀ {m} c (f : Fin m → ℕ) → sum (λ j → c * f j) ≡ c * sum f
  sum-scaleˡ {zero} c f = sym (ℕP.*-zeroʳ c)
  sum-scaleˡ {suc m} c f = trans (cong (c * f F.zero +_) (sum-scaleˡ c (λ j → f (F.suc j))))
    (sym (ℕP.*-distribˡ-+ c (f F.zero) (sum (λ j → f (F.suc j)))))

  sum-scaleʳ : ∀ {m} (f : Fin m → ℕ) c → sum (λ j → f j * c) ≡ sum f * c
  sum-scaleʳ {zero} f c = refl
  sum-scaleʳ {suc m} f c = trans (cong (f F.zero * c +_) (sum-scaleʳ (λ j → f (F.suc j)) c))
    (sym (ℕP.*-distribʳ-+ c (f F.zero) (sum (λ j → f (F.suc j)))))

module _ {n n′} (P : Subset n) (Q : Subset n′) where
  -- P × Q as a subset of Fin (n·n′).
  pairs : Subset (n * n′)
  pairs k = P (proj₁ (remQuot {n} n′ k)) ∧ Q (proj₂ (remQuot {n} n′ k))

  size-pairs : size pairs ≡ size P * size Q
  size-pairs = trans (sum-combine n n′ _) (trans
    (sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {n′} (λ j → trans (cong (λ r → [ P (proj₁ r) ∧ Q (proj₂ r) ]) (remQuot-combine i j)) ([∧] (P i) (Q j))))
      (sum-scaleˡ [ P i ] (λ j → [ Q j ]))))
    (sum-scaleʳ (λ i → [ P i ]) (size Q)))

product-injection : ∀ {n n′ m} (P : Subset n) (Q : Subset n′) (R : Subset m) (h : Fin n → Fin n′ → Fin m) →
  (∀ x y → P x ≡ true → Q y ≡ true → R (h x y) ≡ true) →
  (∀ x y x′ y′ → P x ≡ true → Q y ≡ true → P x′ ≡ true → Q y′ ≡ true → h x y ≡ h x′ y′ → x ≡ x′ × y ≡ y′) →
  size P * size Q ≤ size R
product-injection {n} {n′} P Q R h into inj = subst (_≤ size R) (size-pairs P Q)
  (subset-injection (pairs P Q) R h′ into′ inj′)
  where
  h′ : Fin (n * n′) → Fin _
  h′ k = uncurry h (remQuot {n} n′ k)

  into′ : ∀ k → pairs P Q k ≡ true → R (h′ k) ≡ true
  into′ k p = let (px , qy) = ∧-split {P _} p in into _ _ px qy

  inj′ : ∀ k k′ → pairs P Q k ≡ true → pairs P Q k′ ≡ true → h′ k ≡ h′ k′ → k ≡ k′
  inj′ k k′ p p′ eq = let (px , qy) = ∧-split {P _} p; (px′ , qy′) = ∧-split {P _} p′
                          (x≡ , y≡) = inj _ _ _ _ px qy px′ qy′ eq in
    trans (sym (combine-remQuot {n} n′ k)) (trans (cong₂ combine x≡ y≡) (combine-remQuot {n} n′ k′))
