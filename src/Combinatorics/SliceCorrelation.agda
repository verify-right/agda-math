{-# OPTIONS --safe --without-K #-}
-- Negative correlation of inclusion events on the slice.
--
-- For X uniform of weight w in {0,1}ⁿ and a coordinate set S of size m,
-- Pr[S ⊆ X] = q_m = (w)_m/(n)_m (agda-probability
-- `Probability.SliceMoments.moment`). For disjoint S, T of sizes a, b:
--   q_{a+b} ≤ q_a·q_b,
-- i.e. Pr[S ∪ T ⊆ X] ≤ Pr[S ⊆ X]·Pr[T ⊆ X]: inclusion of disjoint sets is
-- negatively correlated. Cross-multiplied in ℕ, for w ≤ n (`submultiplicative`):
--   (w)_{a+b}·(n)_a·(n)_b ≤ (n)_{a+b}·(w)_a·(w)_b.
-- Proof: (x)_{a+b} = (x)_a·(x − a)_b (`ff-split`), and
-- (w − a)_b·(n)_b ≤ (n − a)_b·(w)_b factor by factor (`shifted`), since
-- (x − a)·y ≤ (y − a)·x for x ≤ y. This is the monomial case of negative
-- association of the slice (Joag-Dev and Proschan 1983, Section 3.2,
-- permutation distributions); it is what the cluster bound
-- E[C(X, j)] ≤ [zʲ] exp(Σ D_s zˢ) needs for components with disjoint
-- vertex sets.
-- References: K. Joag-Dev, F. Proschan, Negative association of random
--   variables with applications, Ann. Statist. 11 (1983) 286–295;
--   Harel–Mousset–Samotij, arXiv:1904.08212v2, Lemma 8.5 (finite
--   fixed-weight version in the HQC report).
module Combinatorics.SliceCorrelation where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (yes; no)
open import Probability.SliceMoments using (ff)

private
  -- ff z (b + 1) = z·ff (z − 1) b.
  ff-suc : ∀ z b → ff z (suc b) ≡ z * ff (z ∸ 1) b
  ff-suc zero b = refl
  ff-suc (suc z) b = refl

  -- (x − a)·y ≤ (y − a)·x for x ≤ y.
  step : ∀ x y a → x ≤ y → (x ∸ a) * y ≤ (y ∸ a) * x
  step x y a x≤y with a NP.≤? x
  ... | no x≱a = NP.≤-trans (NP.≤-reflexive (cong (_* y) (NP.m≤n⇒m∸n≡0 (NP.<⇒≤ (NP.≰⇒> x≱a))))) z≤n
  ... | yes a≤x = subst₂ _≤_ (sym lhs) (sym rhs) core
    where
    x′ = x ∸ a
    y′ = y ∸ a
    x′≤y′ : x′ ≤ y′
    x′≤y′ = NP.∸-monoˡ-≤ a x≤y
    ex : x ≡ a + x′
    ex = sym (NP.m+[n∸m]≡n a≤x)
    ey : y ≡ a + y′
    ey = sym (NP.m+[n∸m]≡n (NP.≤-trans a≤x x≤y))
    lhs : x′ * y ≡ x′ * a + x′ * y′
    lhs = trans (cong (x′ *_) ey) (NP.*-distribˡ-+ x′ a y′)
    rhs : y′ * x ≡ y′ * a + x′ * y′
    rhs = trans (cong (y′ *_) ex) (trans (NP.*-distribˡ-+ y′ a x′) (cong (y′ * a +_) (NP.*-comm y′ x′)))
    core : x′ * a + x′ * y′ ≤ y′ * a + x′ * y′
    core = NP.+-monoˡ-≤ (x′ * y′) (NP.*-monoˡ-≤ a x′≤y′)

ff-split : ∀ x a b → ff x (a + b) ≡ ff x a * ff (x ∸ a) b
ff-split x zero b = sym (NP.+-identityʳ _)
ff-split zero (suc a) b = refl
ff-split (suc x) (suc a) b = trans (cong (suc x *_) (ff-split x a b)) (sym (NP.*-assoc (suc x) (ff x a) _))

-- (x − a)_b·(y)_b ≤ (y − a)_b·(x)_b for x ≤ y.
shifted : ∀ x y a b → x ≤ y → ff (x ∸ a) b * ff y b ≤ ff (y ∸ a) b * ff x b
shifted x y a zero _ = NP.≤-refl
shifted x y a (suc b) x≤y = begin
  ff (x ∸ a) (suc b) * ff y (suc b)
    ≡⟨ cong₂ _*_ (ff-suc (x ∸ a) b) (ff-suc y b) ⟩
  ((x ∸ a) * ff (x ∸ a ∸ 1) b) * (y * ff (y ∸ 1) b)
    ≡⟨ arrange (x ∸ a) (ff (x ∸ a ∸ 1) b) y (ff (y ∸ 1) b) ⟩
  ((x ∸ a) * y) * (ff (x ∸ a ∸ 1) b * ff (y ∸ 1) b)
    ≤⟨ NP.*-mono-≤ (step x y a x≤y) (NP.≤-trans (NP.≤-reflexive (cong (λ t → ff t b * ff (y ∸ 1) b) (swap x a)))
         (shifted (x ∸ 1) (y ∸ 1) a b (NP.∸-monoˡ-≤ 1 x≤y))) ⟩
  ((y ∸ a) * x) * (ff (y ∸ 1 ∸ a) b * ff (x ∸ 1) b)
    ≡⟨ cong (λ t → ((y ∸ a) * x) * (ff t b * ff (x ∸ 1) b)) (sym (swap y a)) ⟩
  ((y ∸ a) * x) * (ff (y ∸ a ∸ 1) b * ff (x ∸ 1) b)
    ≡⟨ arrange′ (y ∸ a) x (ff (y ∸ a ∸ 1) b) (ff (x ∸ 1) b) ⟩
  ((y ∸ a) * ff (y ∸ a ∸ 1) b) * (x * ff (x ∸ 1) b)
    ≡⟨ sym (cong₂ _*_ (ff-suc (y ∸ a) b) (ff-suc x b)) ⟩
  ff (y ∸ a) (suc b) * ff x (suc b) ∎
  where
  open NP.≤-Reasoning
  swap : ∀ z a → z ∸ a ∸ 1 ≡ z ∸ 1 ∸ a
  swap z a = trans (NP.∸-+-assoc z a 1) (trans (cong (z ∸_) (NP.+-comm a 1)) (sym (NP.∸-+-assoc z 1 a)))
  arrange : ∀ p f y g → (p * f) * (y * g) ≡ (p * y) * (f * g)
  arrange = solve-∀
  arrange′ : ∀ p x f g → (p * x) * (f * g) ≡ (p * f) * (x * g)
  arrange′ = solve-∀

-- (w)_{a+b}·(n)_a·(n)_b ≤ (n)_{a+b}·(w)_a·(w)_b for w ≤ n.
submultiplicative : ∀ n w a b → w ≤ n → ff w (a + b) * ff n a * ff n b ≤ ff n (a + b) * ff w a * ff w b
submultiplicative n w a b w≤n = begin
  ff w (a + b) * ff n a * ff n b
    ≡⟨ cong (λ t → t * ff n a * ff n b) (ff-split w a b) ⟩
  ff w a * ff (w ∸ a) b * ff n a * ff n b
    ≡⟨ arrange (ff w a) (ff (w ∸ a) b) (ff n a) (ff n b) ⟩
  (ff w a * ff n a) * (ff (w ∸ a) b * ff n b)
    ≤⟨ NP.*-monoʳ-≤ (ff w a * ff n a) (shifted w n a b w≤n) ⟩
  (ff w a * ff n a) * (ff (n ∸ a) b * ff w b)
    ≡⟨ arrange′ (ff w a) (ff n a) (ff (n ∸ a) b) (ff w b) ⟩
  ff n a * ff (n ∸ a) b * ff w a * ff w b
    ≡⟨ cong (λ t → t * ff w a * ff w b) (sym (ff-split n a b)) ⟩
  ff n (a + b) * ff w a * ff w b ∎
  where
  open NP.≤-Reasoning
  arrange : ∀ p q r s → p * q * r * s ≡ (p * r) * (q * s)
  arrange = solve-∀
  arrange′ : ∀ p r q s → (p * r) * (q * s) ≡ r * q * p * s
  arrange′ = solve-∀
