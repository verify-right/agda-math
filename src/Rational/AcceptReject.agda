{-# OPTIONS --safe --without-K #-}
-- Accept/reject (Metropolis–Hastings) kernels over ℚ.
--
-- From a proposal matrix Q and acceptance probabilities a, the kernel
--   K(x, y) = Q(x, y)·a(x, y) + [x = y]·r(x),
--   r(x)    = Σ_z Q(x, z)·(1 − a(x, z))       (rejected mass stays at x)
-- has the row totals of Q (`row-total`) and is stochastic when Q is and
-- 0 ≤ a ≤ 1 (`stochastic`). If π satisfies detailed balance for the
-- accepted moves, π(x)Q(x,y)a(x,y) = π(y)Q(y,x)a(y,x), and Q has unit
-- row totals, then π is stationary: π K = π (`stationary`).
-- Source: TauCeti `Probability/Kernel/Matrix/AcceptReject.lean`,
-- `sum_acceptRejectMatrix`, `isMarkovKernel_acceptRejectKernel` (finite
-- ℚ counterpart); detailed balance ⇒ stationarity is standard, e.g.
-- Levin–Peres, *Markov Chains and Mixing Times*, 2nd ed., Prop. 1.20.
module Rational.AcceptReject where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _*_; _-_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.Rational
open import Probability.Order using (module Ordered)
open Ordered ordered using (*-mono-nonneg)
import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) using (∑-distrib-+)

module _ {n : ℕ} (Q a : Matrix n n) where

  reject : Fin n → ℚ
  reject x = E (Q x) (λ z → 1ℚ - a x z)

  K : Matrix n n
  K x y = Q x y * a x y + I x y * reject x

  private
    Σ = sum {n}
    ext : ∀ {f g : Fin n → ℚ} → (∀ i → f i ≡ g i) → Σ f ≡ Σ g
    ext {f} {g} e = sum-cong-≋ {n} {f} {g} e
    distrib : ∀ (f g : Fin n → ℚ) → Σ (λ i → f i + g i) ≡ Σ f + Σ g
    distrib = ∑-distrib-+ {n}
    scale : ∀ c (f : Fin n → ℚ) → Σ (λ i → c * f i) ≡ c * Σ f
    scale c f = sym (*-distribˡ-sum {n} c f)
    -- Σ_y [x = y] = 1.
    delta : ∀ x → Σ (λ y → I x y) ≡ 1ℚ
    delta x = trans (ext (λ y → sym (QP.*-identityʳ (I x y)))) (E-pure x (λ _ → 1ℚ))
    -- Σ_z Q·a + r = Σ_z Q.
    accepted+rejected : ∀ x → Σ (λ z → Q x z * a x z) + reject x ≡ Σ (Q x)
    accepted+rejected x = trans (sym (distrib _ _)) (ext (λ z → e (Q x z) (a x z)))
      where
      e : ∀ q b → q * b + q * (1ℚ - b) ≡ q
      e = solve-∀

  -- Σ_y K(x, y) = Σ_y Q(x, y).
  row-total : ∀ x → total (K x) ≡ total (Q x)
  row-total x = begin
    total (K x) ≡⟨ ext (λ y → e (Q x y) (a x y) (I x y) (reject x)) ⟩
    Σ (λ y → Q x y * a x y + reject x * I x y) ≡⟨ distrib _ _ ⟩
    Σ (λ y → Q x y * a x y) + Σ (λ y → reject x * I x y) ≡⟨ cong (Σ (λ y → Q x y * a x y) +_) (trans (scale (reject x) (I x)) (trans (cong (reject x *_) (delta x)) (QP.*-identityʳ _))) ⟩
    Σ (λ y → Q x y * a x y) + reject x ≡⟨ accepted+rejected x ⟩
    Σ (Q x) ≡⟨ ext (λ y → sym (QP.*-identityʳ (Q x y))) ⟩
    total (Q x) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    e : ∀ q b i r → (q * b + i * r) * 1ℚ ≡ q * b + r * i
    e = solve-∀

  private
    nonneg-* : ∀ {p q} → 0ℚ ≤ p → 0ℚ ≤ q → 0ℚ ≤ p * q
    nonneg-* {p} {q} 0≤p 0≤q = QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroʳ p))) (*-mono-nonneg 0≤p 0≤q)
    sub-nonneg : ∀ {p} → p ≤ 1ℚ → 0ℚ ≤ 1ℚ - p
    sub-nonneg {p} p≤1 = QP.≤-trans (QP.≤-reflexive (sym (QP.+-inverseʳ p))) (QP.+-monoˡ-≤ (ℚ.- p) p≤1)

  -- Q stochastic and 0 ≤ a ≤ 1 ⇒ K stochastic.
  stochastic : Stochastic Q → (∀ x y → 0ℚ ≤ a x y) → (∀ x y → a x y ≤ 1ℚ) → Stochastic K
  stochastic sQ a≥0 a≤1 x =
    (λ y → QP.+-mono-≤ {0ℚ} {_} {0ℚ} (nonneg-* (proj₁ (sQ x) y) (a≥0 x y))
             (nonneg-* (nonneg (point x) y) (E-nonneg (proj₁ (sQ x)) (λ z → sub-nonneg (a≤1 x z)))))
    , trans (row-total x) (proj₂ (sQ x))

  -- Detailed balance for accepted moves ⇒ π K = π.
  stationary : (π : Weights n) → (∀ x → total (Q x) ≡ 1ℚ) →
    (∀ x y → π x * (Q x y * a x y) ≡ π y * (Q y x * a y x)) →
    ∀ y → (π >>= K) y ≡ π y
  stationary π total-one balance y = begin
    Σ (λ x → π x * K x y)
      ≡⟨ ext (λ x → trans (e (π x) (Q x y * a x y) (I x y) (reject x)) (cong (_+ (π x * reject x) * I x y) (balance x y))) ⟩
    Σ (λ x → π y * (Q y x * a y x) + (π x * reject x) * I x y)
      ≡⟨ distrib _ _ ⟩
    Σ (λ x → π y * (Q y x * a y x)) + Σ (λ x → (π x * reject x) * I x y)
      ≡⟨ cong₂ _+_ (scale (π y) _) (E-point (λ x → π x * reject x) y) ⟩
    π y * Σ (λ x → Q y x * a y x) + π y * reject y
      ≡⟨ sym (QP.*-distribˡ-+ (π y) _ _) ⟩
    π y * (Σ (λ x → Q y x * a y x) + reject y)
      ≡⟨ cong (π y *_) (trans (accepted+rejected y) (trans (ext (λ z → sym (QP.*-identityʳ (Q y z)))) (total-one y))) ⟩
    π y * 1ℚ
      ≡⟨ QP.*-identityʳ (π y) ⟩
    π y ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    e : ∀ p s i r → p * (s + i * r) ≡ p * s + (p * r) * i
    e = solve-∀
