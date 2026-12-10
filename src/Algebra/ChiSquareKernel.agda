{-# OPTIONS --safe --without-K #-}
-- Chi-square divergence contracts under stochastic kernels.
--
-- Let p = q·t as in `Algebra.ChiSquare` and K(x, y) ≥ 0 a stochastic
-- kernel (Σ_y K(x, y) = 1). The outputs have reference law
-- Q(y) = Σ_x q(x)K(x, y) and real law P(y) = Σ_x q(x)t(x)K(x, y); let s be
-- an output density, P(y) = Q(y)·s(y). Then
--   D₂(pK‖qK) = Σ_y Q (s − 1)² ≤ Σ_x q (t − 1)² = D₂(p‖q)     (`contraction`).
-- Proof: per output, weighted Cauchy–Schwarz with weights qK gives
-- Q·(Q s²) = P² ≤ Q·Σ_x qKt², so Q s² ≤ Σ_x qKt² after cancelling Q
-- (or Q = 0); summing over y and using Σ_y K = 1 gives Σ Q s² ≤ Σ q t².
-- A deterministic map (K a 0/1 matrix) is the special case of merging
-- the rows of a partition. Cancellation of a nonnegative factor is the
-- one extra assumption on the ordered ring (`cancel`; ℚ satisfies it).
-- Related source: pfr 33488bf, PFR/Kullback.lean (data processing for KL);
--   this is the chi-square counterpart.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Data.Sum.Base using (_⊎_)
module Algebra.ChiSquareKernel {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x))
  (cancel : let open CommutativeRing R; open Ordered O in
    ∀ a x y → 0# ≤ a → a * x ≤ a * y → a ≈ 0# ⊎ x ≤ y) where

open CommutativeRing R
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Sum.Base using (inj₁; inj₂)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-comm)
open import Algebra.OrderedSums R O square-nonneg using (weighted-cauchy)
open import Algebra.ChiSquare R O square-nonneg using (D₂; D₂-moment)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)

private
  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {zero} h = ≤-refl
  sum-nonneg {suc n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h Fin.zero) (sum-nonneg (λ i → h (Fin.suc i))))

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  -- Σ_y Σ_x f(x)·K(x, y) = Σ_x f(x) when every row of K sums to 1.
  stochastic : ∀ {X Y} (K : Fin X → Fin Y → Carrier) → (∀ x → sum (K x) ≈ 1#) → (f : Fin X → Carrier) →
    sum (λ y → sum (λ x → f x * K x y)) ≈ sum f
  stochastic {X} {Y} K rows f = trans (∑-comm {Y} {X} (λ y x → f x * K x y))
    (sum-cong-≋ {X} (λ x → trans (sym (*-distribˡ-sum {Y} (f x) (K x))) (trans (*-congˡ (rows x)) (*-identityʳ (f x)))))

module _ {X Y : ℕ} (q t : Fin X → Carrier) (q-nonneg : ∀ x → 0# ≤ q x)
  (q-total : sum q ≈ 1#) (p-total : sum (λ x → q x * t x) ≈ 1#)
  (K : Fin X → Fin Y → Carrier) (K-nonneg : ∀ x y → 0# ≤ K x y) (rows : ∀ x → sum (K x) ≈ 1#)
  (s : Fin Y → Carrier) (density : ∀ y → sum (λ x → q x * t x * K x y) ≈ sum (λ x → q x * K x y) * s y) where

  Q : Fin Y → Carrier
  Q y = sum (λ x → q x * K x y)

  private
    w : Fin Y → Fin X → Carrier
    w y x = q x * K x y

    w-nonneg : ∀ y x → 0# ≤ w y x
    w-nonneg y x = mul-nonneg (q-nonneg x) (K-nonneg x y)

    Q-nonneg : ∀ y → 0# ≤ Q y
    Q-nonneg y = sum-nonneg (w-nonneg y)

    Q-total : sum Q ≈ 1#
    Q-total = trans (stochastic K rows q) q-total

    P-total : sum (λ y → Q y * s y) ≈ 1#
    P-total = trans (sum-cong-≋ {Y} (λ y → sym (density y))) (trans (stochastic K rows (λ x → q x * t x)) p-total)

    S : Fin Y → Carrier
    S y = sum (λ x → w y x * (t x * t x))

    squared : ∀ y → Q y * (Q y * (s y * s y)) ≤ Q y * S y
    squared y = ≤-trans (≤-reflexive (trans (solve 2 (λ a b → a :* (a :* (b :* b)) := (a :* b) :* (a :* b)) refl (Q y) (s y))
        (*-cong (sym (density′ y)) (sym (density′ y)))))
      (weighted-cauchy (w y) t (w-nonneg y))
      where
      density′ : ∀ y → sum (λ x → w y x * t x) ≈ Q y * s y
      density′ y = trans (sum-cong-≋ {X} (λ x → solve 3 (λ q k t → q :* k :* t := q :* t :* k) refl (q x) (K x y) (t x))) (density y)

    per-output : ∀ y → Q y * (s y * s y) ≤ S y
    per-output y with cancel (Q y) (Q y * (s y * s y)) (S y) (Q-nonneg y) (squared y)
    ... | inj₂ le = le
    ... | inj₁ z = ≤-trans (≤-reflexive (trans (*-congʳ z) (zeroˡ _))) (sum-nonneg (λ x → mul-nonneg (w-nonneg y x) (square-nonneg (t x))))

    moments : sum (λ y → Q y * (s y * s y)) ≤ sum (λ x → q x * (t x * t x))
    moments = ≤-trans (sum-mono {Y} per-output)
      (≤-reflexive (trans (sum-cong-≋ {Y} (λ y → sum-cong-≋ {X} (λ x → solve 3 (λ q k u → q :* k :* u := q :* u :* k) refl (q x) (K x y) (t x * t x))))
        (stochastic K rows (λ x → q x * (t x * t x)))))

  contraction : D₂ Q s Q-nonneg Q-total P-total ≤ D₂ q t q-nonneg q-total p-total
  contraction = ≤-trans (≤-reflexive (D₂-moment Q s Q-nonneg Q-total P-total))
    (≤-trans (+-mono moments ≤-refl) (≤-reflexive (sym (D₂-moment q t q-nonneg q-total p-total))))
