{-# OPTIONS --safe --without-K #-}
-- Fibre chain rule for chi-square divergence, in density form.
--
-- A joint reference law q(x, h) has row masses Q_h = Σ_x q(x, h). The real
-- law is p = q·t (`Algebra.ChiSquare`). Suppose t factors through the rows:
--   t(x, h) = s_h · u_h(x),   Σ_x q(x, h)·u_h(x) = Q_h   (row normalisation).
-- Then s is the density of the row marginal P_h = Q_h·s_h, and u_h is the
-- density of the conditional row p_h with respect to q_h. Over any
-- commutative ring:
--   Σ_x q(su)² = s²·Σ_x q(u − 1)² + Q·s²                   (`row`)
--   Σ_{x,h} q t² − 1
--     = (Σ_h Q_h s_h² − 1) + Σ_h s_h²·Σ_x q(x, h)(u_h(x) − 1)²   (`chain`).
-- With D₂ = Σ q t² − 1 this reads
--   D₂(p‖q) = D₂(P‖Q) + Σ_h (P_h²/Q_h)·D₂(p_h‖q_h),
-- since s_h²·Σ_x q (u − 1)² = (P_h²/Q_h)·D₂(p_h‖q_h) when Q_h > 0.
-- The weight is P_h²/Q_h, not P_h. Rows with Q_h = 0 contribute 0 for any
-- choice of s_h, u_h. No order, division or positivity is used.
-- Related source: pfr 33488bf, PFR/Fibring.lean, `rdist_of_indep_eq_sum_fibre`
--   (entropic fibring); this chi-square identity is a derived counterpart.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ChiSquareFibre {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (+_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-distrib-+)
open import Matrix.Ring ring using (sum-neg)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Relation.Binary.Reasoning.Setoid setoid

private
  sq : Carrier → Carrier
  sq x = x * x

module _ {X : ℕ} (q u : Fin X → Carrier) (s : Carrier)
         (normal : sum (λ x → q x * u x) ≈ sum q) where

  row : sum (λ x → q x * sq (s * u x)) ≈ sq s * sum (λ x → q x * sq (u x - 1#)) + sum q * sq s
  row = begin
    sum (λ x → q x * sq (s * u x))
      ≈⟨ sum-cong-≋ {X} (λ x → solve 3 (λ q u s → q :* ((s :* u) :* (s :* u))
            := (s :* s) :* (q :* ((u :- con (+ 1)) :* (u :- con (+ 1)))) :+ (s :* s) :* ((q :* u :+ q :* u) :+ (:- q))) refl (q x) (u x) s) ⟩
    sum (λ x → sq s * (q x * sq (u x - 1#)) + sq s * ((q x * u x + q x * u x) + - q x))
      ≈⟨ ∑-distrib-+ {X} _ _ ⟩
    sum (λ x → sq s * (q x * sq (u x - 1#))) + sum (λ x → sq s * ((q x * u x + q x * u x) + - q x))
      ≈⟨ +-cong (sym (*-distribˡ-sum {X} (sq s) _)) (sym (*-distribˡ-sum {X} (sq s) _)) ⟩
    sq s * sum (λ x → q x * sq (u x - 1#)) + sq s * sum (λ x → (q x * u x + q x * u x) + - q x)
      ≈⟨ +-congˡ (*-congˡ inner) ⟩
    sq s * sum (λ x → q x * sq (u x - 1#)) + sq s * sum q
      ≈⟨ +-congˡ (*-comm (sq s) (sum q)) ⟩
    sq s * sum (λ x → q x * sq (u x - 1#)) + sum q * sq s ∎
    where
    inner : sum (λ x → (q x * u x + q x * u x) + - q x) ≈ sum q
    inner = begin
      sum (λ x → (q x * u x + q x * u x) + - q x)
        ≈⟨ ∑-distrib-+ {X} _ _ ⟩
      sum (λ x → q x * u x + q x * u x) + sum (λ x → - q x)
        ≈⟨ +-cong (∑-distrib-+ {X} _ _) (sum-neg q) ⟩
      (sum (λ x → q x * u x) + sum (λ x → q x * u x)) + - sum q
        ≈⟨ +-cong (+-cong normal normal) refl ⟩
      (sum q + sum q) + - sum q
        ≈⟨ solve 1 (λ m → (m :+ m) :+ (:- m) := m) refl (sum q) ⟩
      sum q ∎

chain : ∀ {X H} (q : Fin X → Fin H → Carrier) (s : Fin H → Carrier) (u : Fin H → Fin X → Carrier)
  (t : Fin X → Fin H → Carrier) → (∀ x h → t x h ≈ s h * u h x) →
  (∀ h → sum (λ x → q x h * u h x) ≈ sum (λ x → q x h)) →
  sum (λ h → sum (λ x → q x h * sq (t x h))) - 1#
    ≈ (sum (λ h → sum (λ x → q x h) * sq (s h)) - 1#)
      + sum (λ h → sq (s h) * sum (λ x → q x h * sq (u h x - 1#)))
chain {X} {H} q s u t factor normal = begin
  sum (λ h → sum (λ x → q x h * sq (t x h))) - 1#
    ≈⟨ +-congʳ (sum-cong-≋ {H} (λ h → trans (sum-cong-≋ {X} (λ x → *-congˡ (*-cong (factor x h) (factor x h))))
         (row (λ x → q x h) (u h) (s h) (normal h)))) ⟩
  sum (λ h → sq (s h) * sum (λ x → q x h * sq (u h x - 1#)) + sum (λ x → q x h) * sq (s h)) - 1#
    ≈⟨ +-congʳ (∑-distrib-+ {H} _ _) ⟩
  (sum (λ h → sq (s h) * sum (λ x → q x h * sq (u h x - 1#))) + sum (λ h → sum (λ x → q x h) * sq (s h))) - 1#
    ≈⟨ solve 2 (λ a b → (a :+ b) :- con (+ 1) := (b :- con (+ 1)) :+ a) refl _ _ ⟩
  (sum (λ h → sum (λ x → q x h) * sq (s h)) - 1#) + sum (λ h → sq (s h) * sum (λ x → q x h * sq (u h x - 1#))) ∎
