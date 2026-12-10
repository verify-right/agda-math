{-# OPTIONS --safe --without-K #-}
-- Pearson chi-square divergence and event transfer.
--
-- Let q be a weight vector (q ≥ 0, Σ q = 1) and p = q·t with Σ q t = 1:
-- t is a density of p with respect to q, which encodes absolute
-- continuity (q x = 0 forces p x = 0) without division. Put
--   D₂(p‖q) = Σ q (t − 1)²                                   (`D₂`).
-- Over an ordered commutative ring with nonnegative squares (ℚ, ℤ):
--   * D₂ ≥ 0 and D₂ = Σ q t² − 1 = Σ p²/q − 1           (`D₂-nonneg`, `D₂-moment`);
--   * for any f with μ = E_q f,
--       (E_p f − E_q f)² ≤ D₂ · E_q (f − μ)²             (`transfer`),
--     by weighted Cauchy–Schwarz with weights q on (t − 1)(f − μ), since
--     Σ q (t − 1) = 0;
--   * for an event (f² = f) with Q = E_q f: (P(A) − Q(A))² ≤ D₂·Q(1 − Q)
--     (`event`);
--   * for signs s² = 1: (Σ (p − q) s)² ≤ D₂ (`signed`); with s the sign of
--     p − q this is (2·TV)² ≤ D₂;
--   * uniform reference q = u with N·u = 1: D₂ = N·Σ p² − 1  (`uniform`).
-- The density t is not unique where q = 0, but D₂ does not depend on it.
-- Related source: pfr 33488bf, PFR/Kullback.lean (`KLDiv_eq_sum`,
--   `KLDiv_nonneg`): the corresponding KL statements; the chi-square
--   versions here are rational counterparts, not ports. Reference:
--   A. B. Tsybakov, Introduction to Nonparametric Estimation, Springer
--   2009, Section 2.4 (χ² divergence).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.ChiSquare {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x)) where

open CommutativeRing R
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-distrib-+)
open import Matrix.Ring ring using (sum-neg)
open import Algebra.OrderedSums R O square-nonneg using (weighted-cauchy-schwarz)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)
open import Relation.Binary.Reasoning.Setoid setoid

private


  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {zero} h = ≤-refl
  sum-nonneg {suc n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h Fin.zero) (sum-nonneg (λ i → h (Fin.suc i))))
    where import Data.Fin.Base as Fin

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  -- Linearity of sums.
  Σ-+ : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i + g i) ≈ sum f + sum g
  Σ-+ {n} f g = ∑-distrib-+ {n} f g

  Σ-- : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i - g i) ≈ sum f - sum g
  Σ-- {n} f g = trans (Σ-+ {n} f (λ i → - g i)) (+-congˡ (sum-neg g))

  Σ-scale : ∀ {n} c (f : Fin n → Carrier) → sum (λ i → f i * c) ≈ sum f * c
  Σ-scale {n} c f = trans (sum-cong-≋ {n} (λ i → *-comm (f i) c)) (trans (sym (*-distribˡ-sum {n} c f)) (*-comm c _))

module _ {n : ℕ} (q t : Fin n → Carrier) (q-nonneg : ∀ i → 0# ≤ q i)
  (q-total : sum q ≈ 1#) (p-total : sum (λ i → q i * t i) ≈ 1#) where

  p : Fin n → Carrier
  p i = q i * t i

  D₂ : Carrier
  D₂ = sum (λ i → q i * ((t i - 1#) * (t i - 1#)))

  D₂-nonneg : 0# ≤ D₂
  D₂-nonneg = sum-nonneg (λ i → mul-nonneg (q-nonneg i) (square-nonneg (t i - 1#)))

  private
    -- Σ q (t − 1) = 0.
    centred : sum (λ i → q i * (t i - 1#)) ≈ 0#
    centred = begin
      sum (λ i → q i * (t i - 1#))         ≈⟨ sum-cong-≋ {n} (λ i → solve 2 (λ q t → q :* (t :- con (+ 1)) := q :* t :- q) refl (q i) (t i)) ⟩
      sum (λ i → q i * t i - q i)          ≈⟨ Σ-- {n} _ q ⟩
      sum (λ i → q i * t i) - sum q        ≈⟨ -‿cong-+ p-total q-total ⟩
      1# - 1#                              ≈⟨ -‿inverseʳ 1# ⟩
      0# ∎
      where -‿cong-+ = λ {a} {b} {c} {d} (e₁ : a ≈ c) (e₂ : b ≈ d) → +-cong e₁ (-‿cong e₂)

  -- D₂ = Σ q t² − 1.
  D₂-moment : D₂ ≈ sum (λ i → q i * (t i * t i)) - 1#
  D₂-moment = begin
    D₂                                                       ≈⟨ sum-cong-≋ {n} (λ i → solve 2 (λ q t → q :* ((t :- con (+ 1)) :* (t :- con (+ 1))) := q :* (t :* t) :- (q :* t :+ q :* t) :+ q) refl (q i) (t i)) ⟩
    sum (λ i → q i * (t i * t i) - (p i + p i) + q i)         ≈⟨ trans (Σ-+ {n} _ q) (+-congʳ (Σ-- {n} _ (λ i → p i + p i))) ⟩
    (sum (λ i → q i * (t i * t i)) - sum (λ i → p i + p i)) + sum q ≈⟨ +-cong (+-congˡ (-‿cong (trans (Σ-+ {n} p p) (+-cong p-total p-total)))) q-total ⟩
    (sum (λ i → q i * (t i * t i)) - (1# + 1#)) + 1#        ≈⟨ solve 1 (λ m → (m :- (con (+ 1) :+ con (+ 1))) :+ con (+ 1) := m :- con (+ 1)) refl _ ⟩
    sum (λ i → q i * (t i * t i)) - 1# ∎

  module _ (f : Fin n → Carrier) where
    μ : Carrier
    μ = sum (λ i → q i * f i)

    variance : Carrier
    variance = sum (λ i → q i * ((f i - μ) * (f i - μ)))

    private
      difference : sum (λ i → p i * f i) - μ ≈ sum (λ i → q i * ((t i - 1#) * (f i - μ)))
      difference = sym (begin
        sum (λ i → q i * ((t i - 1#) * (f i - μ)))
          ≈⟨ sum-cong-≋ {n} (λ i → solve 4 (λ q t f m → q :* ((t :- con (+ 1)) :* (f :- m)) := (q :* t :* f :- q :* f) :- (q :* (t :- con (+ 1))) :* m) refl (q i) (t i) (f i) μ) ⟩
        sum (λ i → (p i * f i - q i * f i) - q i * (t i - 1#) * μ)
          ≈⟨ Σ-- {n} _ _ ⟩
        sum (λ i → p i * f i - q i * f i) - sum (λ i → q i * (t i - 1#) * μ)
          ≈⟨ +-cong (Σ-- {n} _ _) (-‿cong (trans (Σ-scale {n} μ _) (trans (*-congʳ centred) (zeroˡ μ)))) ⟩
        (sum (λ i → p i * f i) - μ) - 0#
          ≈⟨ solve 1 (λ x → x :- con (+ 0) := x) refl _ ⟩
        sum (λ i → p i * f i) - μ ∎)

    transfer : (sum (λ i → p i * f i) - μ) * (sum (λ i → p i * f i) - μ) ≤ D₂ * variance
    transfer = ≤-trans (≤-reflexive (*-cong difference difference))
      (weighted-cauchy-schwarz q (λ i → t i - 1#) (λ i → f i - μ) q-nonneg)

    -- With Σ q = 1, the variance is E_q f² − μ².
    variance-moment : variance ≈ sum (λ i → q i * (f i * f i)) - μ * μ
    variance-moment = begin
      variance
        ≈⟨ sum-cong-≋ {n} (λ i → solve 3 (λ q f m → q :* ((f :- m) :* (f :- m)) := q :* (f :* f) :- ((q :* f) :* m :+ (q :* f) :* m) :+ q :* (m :* m)) refl (q i) (f i) μ) ⟩
      sum (λ i → q i * (f i * f i) - ((q i * f i) * μ + (q i * f i) * μ) + q i * (μ * μ))
        ≈⟨ trans (Σ-+ {n} _ _) (+-cong (trans (Σ-- {n} _ _) (+-congˡ (-‿cong (trans (Σ-+ {n} _ _) (+-cong (Σ-scale {n} μ _) (Σ-scale {n} μ _)))))) (trans (Σ-scale′) (*-congʳ q-total))) ⟩
      (sum (λ i → q i * (f i * f i)) - (μ * μ + μ * μ)) + 1# * (μ * μ)
        ≈⟨ solve 2 (λ s m → (s :- (m :* m :+ m :* m)) :+ con (+ 1) :* (m :* m) := s :- m :* m) refl _ μ ⟩
      sum (λ i → q i * (f i * f i)) - μ * μ ∎
      where
      Σ-scale′ : sum (λ i → q i * (μ * μ)) ≈ sum q * (μ * μ)
      Σ-scale′ = Σ-scale {n} (μ * μ) q

  -- (P(A) − Q(A))² ≤ D₂·Q(1 − Q) for an indicator f (f² = f).
  event : (f : Fin n → Carrier) → (∀ i → f i * f i ≈ f i) →
    (sum (λ i → p i * f i) - μ f) * (sum (λ i → p i * f i) - μ f) ≤ D₂ * (μ f * (1# - μ f))
  event f idem = ≤-trans (transfer f) (*-mono-nonneg D₂-nonneg (≤-reflexive (trans (variance-moment f)
    (trans (+-congʳ (sum-cong-≋ {n} (λ i → *-congˡ (idem i))))
      (solve 1 (λ m → m :- m :* m := m :* (con (+ 1) :- m)) refl (μ f))))))

  -- (Σ (p − q)·s)² ≤ D₂ for signs s with s² = 1.
  signed : (s : Fin n → Carrier) → (∀ i → s i * s i ≈ 1#) →
    sum (λ i → (p i - q i) * s i) * sum (λ i → (p i - q i) * s i) ≤ D₂
  signed s unit = ≤-trans (≤-reflexive (*-cong regroup regroup))
    (≤-trans (weighted-cauchy-schwarz q (λ i → t i - 1#) s q-nonneg)
      (≤-reflexive (trans (*-congˡ (trans (sum-cong-≋ {n} (λ i → trans (*-congˡ (unit i)) (*-identityʳ (q i)))) q-total)) (*-identityʳ D₂))))
    where
    regroup : sum (λ i → (p i - q i) * s i) ≈ sum (λ i → q i * ((t i - 1#) * s i))
    regroup = sum-cong-≋ {n} (λ i → solve 3 (λ q t s → (q :* t :- q) :* s := q :* ((t :- con (+ 1)) :* s)) refl (q i) (t i) (s i))

  -- Uniform reference u with N·u = 1: D₂ = N·Σ p² − 1.
  uniform : ∀ (u N : Carrier) → (∀ i → q i ≈ u) → N * u ≈ 1# → D₂ ≈ N * sum (λ i → p i * p i) - 1#
  uniform u N q≈ Nu = trans D₂-moment (+-congʳ (begin
    sum (λ i → q i * (t i * t i))            ≈⟨ sum-cong-≋ {n} (λ i → trans (*-congʳ (trans (q≈ i) (sym (trans (*-congʳ Nu) (*-identityˡ u)))))
                                                  (solve 3 (λ N u t → (N :* u) :* u :* (t :* t) := N :* ((u :* t) :* (u :* t))) refl N u (t i))) ⟩
    sum (λ i → N * ((u * t i) * (u * t i)))   ≈⟨ trans (sym (*-distribˡ-sum {n} N _)) (*-congˡ (sum-cong-≋ {n} (λ i → *-cong (*-congʳ (sym (q≈ i))) (*-congʳ (sym (q≈ i)))))) ⟩
    N * sum (λ i → p i * p i) ∎))
