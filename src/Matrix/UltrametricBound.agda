{-# OPTIONS --safe --without-K #-}
-- Ultrametric bounds for matrix–vector products.
--
-- Let ∣_∣ map a semiring R to an ordered commutative semiring V of values
-- with ∣x∣ ≥ 0, ∣0∣ ≤ c for c ≥ 0, ∣xy∣ ≤ ∣x∣·∣y∣ and the ultrametric
-- inequality in bounded form: ∣x∣ ≤ c and ∣y∣ ≤ c give ∣x + y∣ ≤ c. Then
-- a finite sum whose terms are bounded by c ≥ 0 is bounded by c, whatever
-- the number of terms (`sum-bound`). Hence if ∣Mᵢⱼ∣ ≤ c and ∣xⱼ∣ ≤ b
-- with c ≥ 0, every entry of Mx is bounded by c·b (`mulVec-bound`): the
-- sup norm grows by at most c. Examples: p-adic absolute values, and the
-- trivial absolute value.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean,
--   `New.norm_mulVec_le_of_nonneg` (constructive counterpart: abstract
--   ultrametric value map instead of a normed field, sup norm given as a
--   coordinatewise bound b); the sum step is Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/Analysis/Normed/Group/Ultra.lean,
--   `IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg`.
open import Algebra.Bundles using (Semiring; CommutativeSemiring)
open import Probability.Order using (Ordered)
module Matrix.UltrametricBound {c ℓ v ℓv ℓ′} (R : Semiring c ℓ) (V : CommutativeSemiring v ℓv)
  (O : Ordered V ℓ′) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Level using (_⊔_)
module R = Semiring R
module V = CommutativeSemiring V
open Ordered O
open import Algebra.Properties.Semiring.Sum R using (sum)

record Ultrametric (∣_∣ : R.Carrier → V.Carrier) : Set (c ⊔ v ⊔ ℓ′) where
  field
    nonneg : ∀ x → V.0# ≤ ∣ x ∣
    zero-bound : ∀ {b} → V.0# ≤ b → ∣ R.0# ∣ ≤ b
    *-bound : ∀ x y → ∣ x R.* y ∣ ≤ ∣ x ∣ V.* ∣ y ∣
    +-bound : ∀ {b} x y → ∣ x ∣ ≤ b → ∣ y ∣ ≤ b → ∣ x R.+ y ∣ ≤ b

module _ {∣_∣ : R.Carrier → V.Carrier} (U : Ultrametric ∣_∣) where
  open Ultrametric U

  sum-bound : ∀ {n} b (f : Fin n → R.Carrier) → V.0# ≤ b → (∀ i → ∣ f i ∣ ≤ b) → ∣ sum f ∣ ≤ b
  sum-bound {ℕ.zero} b f 0≤b h = zero-bound 0≤b
  sum-bound {ℕ.suc n} b f 0≤b h = +-bound (f zero) _ (h zero) (sum-bound b (λ i → f (suc i)) 0≤b (λ i → h (suc i)))

  product-bound : ∀ {x y a b} → V.0# ≤ a → ∣ x ∣ ≤ a → ∣ y ∣ ≤ b → ∣ x R.* y ∣ ≤ a V.* b
  product-bound {x} {y} {a} {b} 0≤a x≤a y≤b = ≤-trans (*-bound x y)
    (≤-trans (≤-trans (≤-reflexive (V.*-comm _ _)) (≤-trans (*-mono-nonneg (nonneg y) x≤a) (≤-reflexive (V.*-comm _ _))))
      (*-mono-nonneg 0≤a y≤b))

  -- (Mx)ᵢ = Σⱼ Mᵢⱼxⱼ is bounded by c·b.
  mulVec-bound : ∀ {m n} (M : Fin m → Fin n → R.Carrier) (x : Fin n → R.Carrier) {a b} →
    V.0# ≤ a → V.0# ≤ b → (∀ i j → ∣ M i j ∣ ≤ a) → (∀ j → ∣ x j ∣ ≤ b) →
    ∀ i → ∣ sum (λ j → M i j R.* x j) ∣ ≤ a V.* b
  mulVec-bound M x {a} {b} 0≤a 0≤b hM hx i =
    sum-bound (a V.* b) _ (≤-trans (≤-reflexive (V.sym (V.zeroʳ a))) (*-mono-nonneg 0≤a 0≤b)) (λ j → product-bound 0≤a (hM i j) (hx j))
