{-# OPTIONS --safe --without-K #-}
-- Expected mixed factorial moments of nested events.
--
-- Events Aₖ, Bₖ (k < J) and G on a finite outcome space with weights w
-- (natural numbers: unnormalized counts). `mixed-sum w i j A B G` is the
-- sum over disjoint index sets I, K with |I| = i, |K| = j of
-- Pr[G ∧ ⋀_I A ∧ ⋀_K B], by the recursion of `Combinatorics.NestedMoments`.
-- Then (`mixed-expectation`, linearity)
--   E[[G]·mixed(A(ω), B(ω), i, j)] = mixed-sum w i j A B G,
-- and if Bₖ ⇒ Aₖ pointwise (`nested-moment`)
--   E[[G]·C(v, j)·C(u − j, i)] = mixed-sum w i j A B G,
-- with u = #{k : Aₖ}, v = #{k : Bₖ}. With `Probability.FactorialMoments`
-- `factorial-markov` this bounds tails of the mixed cost. No independence.
-- Reuse: agda-probability `Probability.Weights` (E, Pr, E-+),
--   `Probability.Joint.indicator-∧`.
module Combinatorics.NestedMomentsExpectation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality
open import Probability.Weights NP.+-*-commutativeSemiring using (Weights; E; E-+; E-cong; Pr; indicator)
open import Probability.Joint NP.+-*-commutativeSemiring using (indicator-∧)
open import Probability.FactorialMoments NP.+-*-commutativeSemiring using (count)
open import Probability.FixedWeight using (choose)
open import Combinatorics.NestedMoments using (pick; mixed; nested)

mixed-sum : ∀ {n J} → Weights n → ℕ → ℕ → (Fin J → Fin n → Bool) → (Fin J → Fin n → Bool) → (Fin n → Bool) → ℕ
mixed-sum {J = zero} w zero zero A B G = Pr w G
mixed-sum {J = zero} w _ _ A B G = 0
mixed-sum {J = suc J} w i j A B G =
  S i j G + pick true (λ i′ → S i′ j (λ ω → G ω ∧ A F.zero ω)) i + pick true (λ j′ → S i j′ (λ ω → G ω ∧ B F.zero ω)) j
  where
  S = λ i j G → mixed-sum w i j (λ k → A (F.suc k)) (λ k → B (F.suc k)) G

private
  pick-zero : ∀ g b (f : ℕ → ℕ) → indicator g * pick b f 0 ≡ 0
  pick-zero g b f = NP.*-zeroʳ (indicator g)

  pick-suc : ∀ g b (f : ℕ → ℕ) k → indicator g * pick b f (suc k) ≡ indicator (g ∧ b) * f k
  pick-suc true true f k = refl
  pick-suc true false f k = refl
  pick-suc false true f k = refl
  pick-suc false false f k = refl

  E-zero : ∀ {n} (w : Weights n) → E w (λ _ → 0) ≡ 0
  E-zero w = trans (E-cong {w = w} (λ _ → refl) (λ _ → refl)) (Probability.Weights.E-scale NP.+-*-commutativeSemiring w 0 (λ _ → 0))
    where import Probability.Weights

  E-split : ∀ {n} (w : Weights n) (g : Fin n → ℕ) (x y z : Fin n → ℕ) →
    E w (λ ω → g ω * (x ω + y ω + z ω)) ≡ E w (λ ω → g ω * x ω) + E w (λ ω → g ω * y ω) + E w (λ ω → g ω * z ω)
  E-split w g x y z = trans (E-cong {w = w} (λ _ → refl) (λ ω → trans (NP.*-distribˡ-+ (g ω) (x ω + y ω) (z ω)) (cong (_+ g ω * z ω) (NP.*-distribˡ-+ (g ω) (x ω) (y ω)))))
    (trans (E-+ w _ _) (cong (_+ E w (λ ω → g ω * z ω)) (E-+ w _ _)))

mixed-expectation : ∀ {n J} (w : Weights n) (A B : Fin J → Fin n → Bool) (G : Fin n → Bool) i j →
  E w (λ ω → indicator (G ω) * mixed (λ k → A k ω) (λ k → B k ω) i j) ≡ mixed-sum w i j A B G
mixed-expectation {J = zero} w A B G zero zero = E-cong {w = w} (λ _ → refl) (λ ω → NP.*-identityʳ _)
mixed-expectation {J = zero} w A B G zero (suc j) = trans (E-cong {w = w} (λ _ → refl) (λ ω → NP.*-zeroʳ (indicator (G ω)))) (E-zero w)
mixed-expectation {J = zero} w A B G (suc i) zero = trans (E-cong {w = w} (λ _ → refl) (λ ω → NP.*-zeroʳ (indicator (G ω)))) (E-zero w)
mixed-expectation {J = zero} w A B G (suc i) (suc j) = trans (E-cong {w = w} (λ _ → refl) (λ ω → NP.*-zeroʳ (indicator (G ω)))) (E-zero w)
mixed-expectation {J = suc J} w A B G i j = trans (E-split w (λ ω → indicator (G ω)) _ _ _)
  (cong₂ _+_ (cong₂ _+_ (IH G i j) (first i)) (second j))
  where
  A′ = λ k → A (F.suc k)
  B′ = λ k → B (F.suc k)
  R = λ ω → mixed (λ k → A′ k ω) (λ k → B′ k ω)
  IH = mixed-expectation w A′ B′
  first : ∀ i → E w (λ ω → indicator (G ω) * pick (A F.zero ω) (λ i′ → R ω i′ j) i)
              ≡ pick true (λ i′ → mixed-sum w i′ j A′ B′ (λ ω → G ω ∧ A F.zero ω)) i
  first zero = trans (E-cong {w = w} (λ _ → refl) (λ ω → pick-zero (G ω) (A F.zero ω) (λ i′ → R ω i′ j))) (E-zero w)
  first (suc i′) = trans (E-cong {w = w} (λ _ → refl) (λ ω → pick-suc (G ω) (A F.zero ω) _ i′)) (IH (λ ω → G ω ∧ A F.zero ω) i′ j)
  second : ∀ j → E w (λ ω → indicator (G ω) * pick (B F.zero ω) (λ j′ → R ω i j′) j)
              ≡ pick true (λ j′ → mixed-sum w i j′ A′ B′ (λ ω → G ω ∧ B F.zero ω)) j
  second zero = trans (E-cong {w = w} (λ _ → refl) (λ ω → pick-zero (G ω) (B F.zero ω) (λ j′ → R ω i j′))) (E-zero w)
  second (suc j′) = trans (E-cong {w = w} (λ _ → refl) (λ ω → pick-suc (G ω) (B F.zero ω) _ j′)) (IH (λ ω → G ω ∧ B F.zero ω) i j′)

-- E[[G]·C(v, j)·C(u − j, i)] for nested events Bₖ ⇒ Aₖ.
nested-moment : ∀ {n J} (w : Weights n) (A B : Fin J → Fin n → Bool) (G : Fin n → Bool) →
  (∀ k ω → B k ω ≡ true → A k ω ≡ true) → ∀ i j →
  E w (λ ω → indicator (G ω) * (choose (count (λ k → B k ω)) j * choose (count (λ k → A k ω) ∸ j) i)) ≡ mixed-sum w i j A B G
nested-moment w A B G h i j = trans (E-cong {w = w} (λ _ → refl) (λ ω → cong (indicator (G ω) *_) (sym (nested (λ k → A k ω) (λ k → B k ω) (λ k → h k ω) i j))))
  (mixed-expectation w A B G i j)
