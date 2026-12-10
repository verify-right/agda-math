{-# OPTIONS --safe --without-K #-}
-- Kernels of positive type from Gram factorizations.
--
-- A kernel K on Fin N is of positive type if Σ_{x,y} c_x c_y K(x, y) ≥ 0
-- for every c. If K(x, y) = ⟨u_x, u_y⟩ (an explicit Gram factorization),
-- the quadratic form is ‖Σ_x c_x u_x‖² (`gram-form`), a sum of squares,
-- hence ≥ 0 over an ordered ring with nonnegative squares (`gram-positive`).
-- The pointwise product of two Gram kernels is the Gram kernel of
-- u_x ⊗ v_x (`Algebra.GramProduct.tensor-dot`), so it is again of positive
-- type (`product-positive`, the Schur product theorem for factored
-- kernels). On a finite group, a function f with f(a⁻¹b) = ⟨u_a, u_b⟩ is
-- of positive type in this sense with K(a, b) = f(a⁻¹b).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/New/Spanning/SecondMoment/PositiveType.lean (positive type
--   defined by Gram vectors); leanprover-community/riemann-hypothesis
--   0238554e06aa2f729492dc42ee84ac9d552fa472,
--   src/New/Spanning/MainTerm/SieveSystem.lean, `New.posSemidef_prod_mul`
--   (constructive counterpart with explicit factors).
-- Related: `Bits.PositiveType` (Fourier certificate on 𝔽₂ⁿ).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.GramKernel {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x)) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Algebra.GramProduct commutativeSemiring using (dot; tensor; tensor-dot)

form : ∀ {N} → (Fin N → Fin N → Carrier) → (Fin N → Carrier) → Carrier
form K c = sum (λ x → sum (λ y → c x * c y * K x y))

PositiveType : ∀ {N} → (Fin N → Fin N → Carrier) → Set _
PositiveType {N} K = ∀ (c : Fin N → Carrier) → 0# ≤ form K c

private
  Σ-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
  Σ-cong {n} {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

-- Σ c_x c_y ⟨u_x, u_y⟩ = ‖Σ c_x u_x‖².
gram-form : ∀ {N p} (u : Fin N → Fin p → Carrier) (c : Fin N → Carrier) →
  form (λ x y → dot (u x) (u y)) c ≈ dot (λ i → sum (λ x → c x * u x i)) (λ i → sum (λ y → c y * u y i))
gram-form {N} {p} u c = sym (begin
  dot (λ i → sum (λ x → c x * u x i)) (λ i → sum (λ y → c y * u y i))
    ≈⟨ Σ-cong (λ i → *-distribʳ-sum (sum (λ y → c y * u y i)) (λ x → c x * u x i)) ⟩
  sum (λ i → sum (λ x → c x * u x i * sum (λ y → c y * u y i)))
    ≈⟨ Σ-cong (λ i → Σ-cong (λ x → *-distribˡ-sum (c x * u x i) (λ y → c y * u y i))) ⟩
  sum (λ i → sum (λ x → sum (λ y → c x * u x i * (c y * u y i))))
    ≈⟨ CM.∑-comm {p} {N} (λ i x → sum (λ y → c x * u x i * (c y * u y i))) ⟩
  sum (λ x → sum (λ i → sum (λ y → c x * u x i * (c y * u y i))))
    ≈⟨ Σ-cong (λ x → CM.∑-comm {p} {N} (λ i y → c x * u x i * (c y * u y i))) ⟩
  sum (λ x → sum (λ y → sum (λ i → c x * u x i * (c y * u y i))))
    ≈⟨ Σ-cong (λ x → Σ-cong (λ y → trans (Σ-cong (λ i → regroup (c x) (c y) (u x i) (u y i))) (sym (*-distribˡ-sum (c x * c y) (λ i → u x i * u y i))))) ⟩
  sum (λ x → sum (λ y → c x * c y * dot (u x) (u y))) ∎)
  where
  open import Ring.IntegerSolver R using (solve; _:=_; _:*_)
  regroup : ∀ a b x y → a * x * (b * y) ≈ a * b * (x * y)
  regroup a b x y = solve 4 (λ a b x y → a :* x :* (b :* y) := a :* b :* (x :* y)) refl a b x y

gram-positive : ∀ {N p} (u : Fin N → Fin p → Carrier) → PositiveType (λ x y → dot (u x) (u y))
gram-positive {N} {p} u c = ≤-trans (≤-trans (≤-reflexive (sym (CM.sum-replicate-zero p))) (sum-mono (λ i → square-nonneg (w i)))) (≤-reflexive (sym (gram-form u c)))
  where w = λ i → sum (λ x → c x * u x i)

product-positive : ∀ {N p q} (u : Fin N → Fin p → Carrier) (v : Fin N → Fin q → Carrier) →
  PositiveType (λ x y → dot (u x) (u y) * dot (v x) (v y))
product-positive u v c = ≤-trans (gram-positive (λ x → tensor (u x) (v x)) c)
  (≤-reflexive (Σ-cong (λ x → Σ-cong (λ y → *-congˡ (tensor-dot (u x) (u y) (v x) (v y))))))
