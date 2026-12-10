{-# OPTIONS --safe --without-K #-}
-- Convolution lowers collision probability, with an exact gap.
--
-- Let G be a finite group enumerated as Fin N with subtraction _⊖_ such
-- that z ↦ z ⊖ y permutes G (`shift`: Σ_z f(z ⊖ y) = Σ_z f z). For weights
-- p, q with Σ q = 1 put (p * q)(z) = Σ_y q(y)·p(z ⊖ y) (`conv`). Then
--   2·(C(p) − C(p * q)) = Σ_{y,y′} q(y)q(y′)·Σ_z (p(z ⊖ y) − p(z ⊖ y′))²
-- (`collision-gap`), so over an ordered ring with q ≥ 0 and 1 + 1
-- cancellable, C(p * q) ≤ C(p); here this is stated as
-- 2·C(p * q) ≤ 2·C(p) (`collision-decreases`). If p * q ≤ m pointwise
-- follows from p ≤ m: (p * q)(z) ≤ m·Σ q = m (`max-decreases`).
-- Equality holds exactly when p is invariant under all differences of
-- the support of q; the classification of zero gap is not formalized
-- here.
-- Source: pfr 33488bf, PFR/ForMathlib/Entropy/Group.lean,
--   `max_entropy_le_entropy_add` (entropy analogue); PFR/HundredPercent.lean
--   (zero-gap classification). The collision identity is an elementary
--   counterpart, not a port.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Algebra.Properties.Semiring.Sum as Sum
module Algebra.ConvolutionCollision {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x))
  {N : ℕ} (_⊖_ : Fin N → Fin N → Fin N)
  (shift : ∀ y (f : Fin N → CommutativeRing.Carrier R) →
     CommutativeRing._≈_ R (Sum.sum (CommutativeRing.semiring R) (λ z → f (z ⊖ y))) (Sum.sum (CommutativeRing.semiring R) f)) where

open CommutativeRing R
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (zero; suc)
import Data.Fin.Base as Fin
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-comm; ∑-distrib-+)
open import Matrix.Ring ring using (sum-neg)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_)
open import Relation.Binary.Reasoning.Setoid setoid

private
  Σ-+ : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i + g i) ≈ sum f + sum g
  Σ-+ {n} = ∑-distrib-+ {n}

  Σ-- : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i - g i) ≈ sum f - sum g
  Σ-- {n} f g = trans (Σ-+ {n} f (λ i → - g i)) (+-congˡ (sum-neg g))

  Σ-scaleˡ : ∀ {n} a (f : Fin n → Carrier) → sum (λ i → a * f i) ≈ a * sum f
  Σ-scaleˡ {n} a f = sym (*-distribˡ-sum {n} a f)

  Σ-scaleʳ : ∀ {n} a (f : Fin n → Carrier) → sum (λ i → f i * a) ≈ sum f * a
  Σ-scaleʳ {n} a f = trans (sum-cong-≋ {n} (λ i → *-comm (f i) a)) (trans (Σ-scaleˡ {n} a f) (*-comm a _))

  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {zero} h = ≤-refl
  sum-nonneg {suc n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h Fin.zero) (sum-nonneg (λ i → h (Fin.suc i))))

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

collision : (Fin N → Carrier) → Carrier
collision p = sum (λ z → p z * p z)

conv : (Fin N → Carrier) → (Fin N → Carrier) → Fin N → Carrier
conv p q z = sum (λ y → q y * p (z ⊖ y))

module _ (p q : Fin N → Carrier) (q-total : sum q ≈ 1#) where

  private
    -- Σ_z p(z ⊖ y)·p(z ⊖ y′), the shared of two translates.
    shared : Fin N → Fin N → Carrier
    shared y y′ = sum (λ z → p (z ⊖ y) * p (z ⊖ y′))

    -- Σ_z (p(z ⊖ y) − p(z ⊖ y′))² = 2·C(p) − 2·shared.
    spread : ∀ y y′ → sum (λ z → (p (z ⊖ y) - p (z ⊖ y′)) * (p (z ⊖ y) - p (z ⊖ y′)))
                    ≈ (collision p + collision p) - (shared y y′ + shared y y′)
    spread y y′ = begin
      sum (λ z → (a z - b z) * (a z - b z))
        ≈⟨ sum-cong-≋ {N} (λ z → solve 2 (λ a b → (a :- b) :* (a :- b) := (a :* a :+ b :* b) :- (a :* b :+ a :* b)) refl (a z) (b z)) ⟩
      sum (λ z → (a z * a z + b z * b z) - (a z * b z + a z * b z))
        ≈⟨ trans (Σ-- {N} _ _) (+-cong (Σ-+ {N} _ _) (-‿cong (Σ-+ {N} _ _))) ⟩
      (sum (λ z → a z * a z) + sum (λ z → b z * b z)) - (shared y y′ + shared y y′)
        ≈⟨ +-congʳ (+-cong (shift y (λ z → p z * p z)) (shift y′ (λ z → p z * p z))) ⟩
      (collision p + collision p) - (shared y y′ + shared y y′) ∎
      where
      a = λ z → p (z ⊖ y)
      b = λ z → p (z ⊖ y′)

    -- Σ_{y,y′} q q′ shared = C(p * q).
    mixed : sum (λ y → sum (λ y′ → q y * q y′ * shared y y′)) ≈ collision (conv p q)
    mixed = begin
      sum (λ y → sum (λ y′ → q y * q y′ * sum (λ z → p (z ⊖ y) * p (z ⊖ y′))))
        ≈⟨ sum-cong-≋ {N} (λ y → sum-cong-≋ {N} (λ y′ → trans (sym (Σ-scaleˡ {N} (q y * q y′) _))
             (sum-cong-≋ {N} (λ z → solve 4 (λ a b u v → a :* b :* (u :* v) := (a :* u) :* (b :* v)) refl (q y) (q y′) (p (z ⊖ y)) (p (z ⊖ y′)))))) ⟩
      sum (λ y → sum (λ y′ → sum (λ z → (q y * p (z ⊖ y)) * (q y′ * p (z ⊖ y′)))))
        ≈⟨ sum-cong-≋ {N} (λ y → ∑-comm {N} {N} (λ y′ z → (q y * p (z ⊖ y)) * (q y′ * p (z ⊖ y′)))) ⟩
      sum (λ y → sum (λ z → sum (λ y′ → (q y * p (z ⊖ y)) * (q y′ * p (z ⊖ y′)))))
        ≈⟨ ∑-comm {N} {N} (λ y z → sum (λ y′ → (q y * p (z ⊖ y)) * (q y′ * p (z ⊖ y′)))) ⟩
      sum (λ z → sum (λ y → sum (λ y′ → (q y * p (z ⊖ y)) * (q y′ * p (z ⊖ y′)))))
        ≈⟨ sum-cong-≋ {N} (λ z → trans (sum-cong-≋ {N} (λ y → Σ-scaleˡ {N} (q y * p (z ⊖ y)) _)) (Σ-scaleʳ {N} (conv p q z) _)) ⟩
      collision (conv p q) ∎

  collision-gap : (collision p + collision p) - (collision (conv p q) + collision (conv p q))
    ≈ sum (λ y → sum (λ y′ → q y * q y′ * sum (λ z → (p (z ⊖ y) - p (z ⊖ y′)) * (p (z ⊖ y) - p (z ⊖ y′)))))
  collision-gap = sym (begin
    sum (λ y → sum (λ y′ → q y * q y′ * sum (λ z → (p (z ⊖ y) - p (z ⊖ y′)) * (p (z ⊖ y) - p (z ⊖ y′)))))
      ≈⟨ sum-cong-≋ {N} (λ y → sum-cong-≋ {N} (λ y′ → trans (*-congˡ (spread y y′))
           (solve 3 (λ w c o → w :* ((c :+ c) :- (o :+ o)) := (w :* c :+ w :* c) :- (w :* o :+ w :* o)) refl (q y * q y′) (collision p) (shared y y′)))) ⟩
    sum (λ y → sum (λ y′ → (W y y′ * collision p + W y y′ * collision p) - (W y y′ * shared y y′ + W y y′ * shared y y′)))
      ≈⟨ sum-cong-≋ {N} (λ y → trans (Σ-- {N} _ _) (+-cong (Σ-+ {N} _ _) (-‿cong (Σ-+ {N} _ _)))) ⟩
    sum (λ y → (sum (λ y′ → W y y′ * collision p) + sum (λ y′ → W y y′ * collision p)) - (sum (λ y′ → W y y′ * shared y y′) + sum (λ y′ → W y y′ * shared y y′)))
      ≈⟨ trans (Σ-- {N} _ _) (+-cong (Σ-+ {N} _ _) (-‿cong (Σ-+ {N} _ _))) ⟩
    (T + T) - (sum (λ y → sum (λ y′ → W y y′ * shared y y′)) + sum (λ y → sum (λ y′ → W y y′ * shared y y′)))
      ≈⟨ +-cong (+-cong weights weights) (-‿cong (+-cong mixed mixed)) ⟩
    (collision p + collision p) - (collision (conv p q) + collision (conv p q)) ∎)
    where
    W = λ y y′ → q y * q y′
    T = sum (λ y → sum (λ y′ → W y y′ * collision p))
    weights : T ≈ collision p
    weights = begin
      T                                                   ≈⟨ sum-cong-≋ {N} (λ y → trans (Σ-scaleʳ {N} (collision p) (W y)) (*-congʳ (trans (Σ-scaleˡ {N} (q y) q) (trans (*-congˡ q-total) (*-identityʳ (q y)))))) ⟩
      sum (λ y → q y * collision p)                       ≈⟨ Σ-scaleʳ {N} (collision p) q ⟩
      sum q * collision p                                 ≈⟨ trans (*-congʳ q-total) (*-identityˡ _) ⟩
      collision p ∎

  collision-decreases : (∀ y → 0# ≤ q y) → collision (conv p q) + collision (conv p q) ≤ collision p + collision p
  collision-decreases q-nonneg = ≤-trans (≤-reflexive (sym (+-identityʳ B)))
    (≤-trans (+-mono ≤-refl gap-nonneg) (≤-reflexive (solve 2 (λ a b → b :+ (a :- b) := a) refl A B)))
    where
    A = collision p + collision p
    B = collision (conv p q) + collision (conv p q)
    gap-nonneg : 0# ≤ (collision p + collision p) - (collision (conv p q) + collision (conv p q))
    gap-nonneg = ≤-trans (sum-nonneg (λ y → sum-nonneg (λ y′ → mul-nonneg (mul-nonneg (q-nonneg y) (q-nonneg y′))
      (sum-nonneg (λ z → square-nonneg (p (z ⊖ y) - p (z ⊖ y′))))))) (≤-reflexive (sym collision-gap))

  max-decreases : (∀ y → 0# ≤ q y) → (m : Carrier) → (∀ z → p z ≤ m) → ∀ z → conv p q z ≤ m
  max-decreases q-nonneg m bound z = ≤-trans (sum-mono {N} (λ y → *-mono-nonneg (q-nonneg y) (bound (z ⊖ y))))
    (≤-reflexive (trans (Σ-scaleʳ {N} m q) (trans (*-congʳ q-total) (*-identityˡ m))))
