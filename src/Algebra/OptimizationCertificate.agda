{-# OPTIONS --safe --without-K #-}
-- Lower bounds for an expected cost from a weight-collision bound.
--
-- Costs cᵢ, weights pᵢ ≥ 0 with Σpᵢ = 1, a threshold a and any hᵢ with
-- hᵢ ≥ 0 and hᵢ ≥ a − cᵢ (e.g. hᵢ = max(a − cᵢ, 0)); S = Σhᵢ². Then
--   a − Σpᵢcᵢ ≤ Σpᵢhᵢ                              (`deficit`)
--   (Σpᵢhᵢ)² ≤ μ·S   if Σpᵢ² ≤ μ                    (`deficit-square`)
--   2b·(a − Σpᵢcᵢ) ≤ μ + b²·S   for b ≥ 0          (`tangent`)
-- `tangent` comes from Σ(pᵢ − b·hᵢ)² ≥ 0; it is the cross-multiplied form
-- of Σpᵢcᵢ ≥ a − (μ/b + b·S)/2. With an order in which squares of
-- nonnegative elements reflect ≤ (`Reflect`), L ≤ a and μS ≤ (a − L)²
-- give L ≤ Σpᵢcᵢ (`threshold`). No square roots or limits are used.
-- Works over any ordered commutative ring in which squares are
-- nonnegative (ℚ, ℤ).
-- Source: constructive alternative to ePrint 2025/889, Theorem 1 (related
--   result: same bound, stated with certificates instead of optimization).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.OptimizationCertificate {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x)) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Algebra.OrderedSums R O square-nonneg using (cauchy-schwarz)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)

private
  Σ-+ : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i + g i) ≈ sum f + sum g
  Σ-+ f g = CM.∑-distrib-+ f g

  Σ-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
  Σ-cong {n} {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {n} {f = f} h = ≤-trans (≤-reflexive (sym (CM.sum-replicate-zero n))) (sum-mono {f = λ _ → 0#} h)


module Certified {n} (p cost h : Fin n → Carrier) (a : Carrier)
  (p-nonneg : ∀ i → 0# ≤ p i) (p-sum : sum p ≈ 1#)
  (h-nonneg : ∀ i → 0# ≤ h i) (h-gap : ∀ i → a - cost i ≤ h i) where

  mean deficit-weight S : Carrier
  mean = sum (λ i → p i * cost i)
  deficit-weight = sum (λ i → p i * h i)
  S = sum (λ i → h i * h i)

  deficit : a - mean ≤ deficit-weight
  deficit = ≤-trans (≤-reflexive split) (sum-mono (λ i → *-mono-nonneg (p-nonneg i) (h-gap i)))
    where
    -- a − Σpc = Σ p(a − c), as Σ p(a − c) + Σ pc = a·Σp = a.
    split : a - mean ≈ sum (λ i → p i * (a - cost i))
    split = begin
      a - mean                                                  ≈⟨ +-congʳ (sym (trans (*-congˡ p-sum) (*-identityʳ a))) ⟩
      a * sum p - mean                                          ≈⟨ +-congʳ (*-distribˡ-sum a p) ⟩
      sum (λ i → a * p i) - mean                                ≈⟨ +-congʳ (Σ-cong (λ i → solve 3 (λ a p c → a :* p := p :* (a :- c) :+ p :* c) refl a (p i) (cost i))) ⟩
      sum (λ i → p i * (a - cost i) + p i * cost i) - mean       ≈⟨ +-congʳ (Σ-+ (λ i → p i * (a - cost i)) (λ i → p i * cost i)) ⟩
      sum (λ i → p i * (a - cost i)) + mean - mean               ≈⟨ solve 2 (λ x y → x :+ y :- y := x) refl _ mean ⟩
      sum (λ i → p i * (a - cost i)) ∎
      where open import Relation.Binary.Reasoning.Setoid setoid

  deficit-square : ∀ μ → sum (λ i → p i * p i) ≤ μ → deficit-weight * deficit-weight ≤ μ * S
  deficit-square μ collision = ≤-trans (cauchy-schwarz p h)
    (≤-trans (≤-reflexive (*-comm _ S)) (≤-trans (*-mono-nonneg (sum-nonneg (λ i → square-nonneg (h i))) collision) (≤-reflexive (*-comm S μ))))

  -- 2b·Σph ≤ Σp² + b²·S, from 0 ≤ Σ(p − bh)².
  tangent-weight : ∀ b → (b + b) * deficit-weight ≤ sum (λ i → p i * p i) + b * b * S
  tangent-weight b = ≤-trans (≤-reflexive (sym (+-identityʳ _)))
    (≤-trans (+-mono ≤-refl (sum-nonneg (λ i → square-nonneg (p i - b * h i)))) (≤-reflexive identity))
    where
    open import Relation.Binary.Reasoning.Setoid setoid
    identity : (b + b) * deficit-weight + sum (λ i → (p i - b * h i) * (p i - b * h i)) ≈ sum (λ i → p i * p i) + b * b * S
    identity = begin
      (b + b) * deficit-weight + sum (λ i → (p i - b * h i) * (p i - b * h i))
        ≈⟨ +-congʳ (*-distribˡ-sum (b + b) (λ i → p i * h i)) ⟩
      sum (λ i → (b + b) * (p i * h i)) + sum (λ i → (p i - b * h i) * (p i - b * h i))
        ≈⟨ sym (Σ-+ (λ i → (b + b) * (p i * h i)) (λ i → (p i - b * h i) * (p i - b * h i))) ⟩
      sum (λ i → (b + b) * (p i * h i) + (p i - b * h i) * (p i - b * h i))
        ≈⟨ Σ-cong (λ i → solve 3 (λ b p h → (b :+ b) :* (p :* h) :+ (p :- b :* h) :* (p :- b :* h) := p :* p :+ b :* b :* (h :* h)) refl b (p i) (h i)) ⟩
      sum (λ i → p i * p i + b * b * (h i * h i))
        ≈⟨ Σ-+ (λ i → p i * p i) (λ i → b * b * (h i * h i)) ⟩
      sum (λ i → p i * p i) + sum (λ i → b * b * (h i * h i))
        ≈⟨ +-congˡ (sym (*-distribˡ-sum (b * b) (λ i → h i * h i))) ⟩
      sum (λ i → p i * p i) + b * b * S ∎

  tangent : ∀ μ b → sum (λ i → p i * p i) ≤ μ → 0# ≤ b → (b + b) * (a - mean) ≤ μ + b * b * S
  tangent μ b collision b-nonneg = ≤-trans (*-mono-nonneg (≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono b-nonneg b-nonneg)) deficit)
    (≤-trans (tangent-weight b) (+-mono collision ≤-refl))

  -- If squares of nonnegative elements reflect ≤, then L ≤ a and
  -- μS ≤ (a − L)² certify L ≤ Σpᵢcᵢ.
  module Threshold (reflect : ∀ {x y} → 0# ≤ x → 0# ≤ y → x * x ≤ y * y → x ≤ y) where
    private
      shift : ∀ {x y} → x ≤ y → 0# ≤ y - x
      shift {x} {y} h = ≤-trans (≤-reflexive (sym (-‿inverseʳ x))) (+-mono h ≤-refl)

      back : ∀ {m L} → a - m ≤ a - L → L ≤ m
      back {m} {L} h = ≤-trans (≤-reflexive (solve 3 (λ a m L → L := (a :- m) :+ (m :+ L :- a)) refl a m L))
        (≤-trans (+-mono h ≤-refl) (≤-reflexive (solve 3 (λ a m L → (a :- L) :+ (m :+ L :- a) := m) refl a m L)))

    threshold : ∀ μ L → sum (λ i → p i * p i) ≤ μ → L ≤ a → μ * S ≤ (a - L) * (a - L) → L ≤ mean
    threshold μ L collision L≤a certificate = back (≤-trans deficit
      (reflect (sum-nonneg (λ i → ≤-trans (≤-reflexive (sym (zeroʳ (p i)))) (*-mono-nonneg (p-nonneg i) (h-nonneg i)))) (shift L≤a)
        (≤-trans (deficit-square μ collision) certificate)))
