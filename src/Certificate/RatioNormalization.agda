{-# OPTIONS --safe --without-K #-}
-- Certified normalization of a distribution given by adjacent ratios.
--
-- Unnormalized masses r₀, r₁, … with r₀ = 1 (an anchor) and
-- r_{k+1}·q_k = r_k·p_k for natural numbers p_k and q_k > 0 (the ratio
-- p_k/q_k). With a scale S ∈ ℕ, rounding down and up,
--   L₀ = U₀ = S,  L_{k+1} = ⌊L_k p_k / q_k⌋,  U_{k+1} = ⌈U_k p_k / q_k⌉,
-- encloses the scaled masses: L_k ≤ S·r_k ≤ U_k (`enclosed`). Then for
-- P(k) = r_k / Σ_j r_j, cross-multiplied,
--   L_k·Σ_j r_j ≤ r_k·Σ_j U_j   and   r_k·Σ_j L_j ≤ U_k·Σ_j r_j
-- (`probability-bounds`), i.e. L_k/ΣU ≤ P(k) ≤ U_k/ΣL. Masses before the
-- anchor are handled by the same theorem with reciprocal ratios.
-- The ring is ordered; ℕ embeds by n ↦ n·1, and we assume cancellation of
-- positive naturals (true in ℚ), the only use of division.
-- Source: HQC decoding-failure analyses (binomial and hypergeometric
--   shell weights); standard interval arithmetic.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Data.Nat.Base as ℕ using (ℕ)
import Algebra.Properties.Semiring.Mult as Mult
module Certificate.RatioNormalization {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (cancel : ∀ (q : ℕ) x y → Ordered._≤_ O (CommutativeRing._*_ R x (Mult._×_ (CommutativeRing.semiring R) (ℕ.suc q) (CommutativeRing.1# R)))
                                        (CommutativeRing._*_ R y (Mult._×_ (CommutativeRing.semiring R) (ℕ.suc q) (CommutativeRing.1# R))) →
                             Ordered._≤_ O x y) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×1-homo-*)
open import Data.Nat.Base using (zero; suc; _/_; _%_)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (m/n*n≤m; m≡m%n+[m/n]*n; m%n<n)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)

ι : ℕ → Carrier
ι n = n × 1#

ι-nonneg : ∀ n → 0# ≤ ι n
ι-nonneg zero = ≤-refl
ι-nonneg (suc n) = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono 0≤1 (ι-nonneg n))

ι-mono : ∀ {m n} → m ℕ.≤ n → ι m ≤ ι n
ι-mono {zero} {n} _ = ι-nonneg n
ι-mono {suc m} {suc n} (ℕ.s≤s h) = +-mono ≤-refl (ι-mono h)

-- ⌈a / (q+1)⌉.
ceil : ℕ → ℕ → ℕ
ceil a q = (a ℕ.+ q) / suc q

private
  floor-below : ∀ a q → (a / suc q) ℕ.* suc q ℕ.≤ a
  floor-below a q = m/n*n≤m a (suc q)

  ceil-above : ∀ a q → a ℕ.≤ ceil a q ℕ.* suc q
  ceil-above a q = ℕP.+-cancelʳ-≤ q a _ (ℕP.≤-trans (ℕP.≤-reflexive (m≡m%n+[m/n]*n (a ℕ.+ q) (suc q)))
    (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm ((a ℕ.+ q) % suc q) _)) (ℕP.+-monoʳ-≤ _ (ℕP.≤-pred (m%n<n (a ℕ.+ q) (suc q))))))

  scaleʳ : ∀ {x y} z → 0# ≤ z → x ≤ y → x * z ≤ y * z
  scaleʳ {x} {y} z z≥0 h = ≤-trans (≤-reflexive (*-comm x z)) (≤-trans (*-mono-nonneg z≥0 h) (≤-reflexive (*-comm z y)))

-- One step: from L ≤ S·r and r′·(q+1) = r·p get ⌊L·p/(q+1)⌋ ≤ S·r′.
step-lower : ∀ L S p q {r r′} → r′ * ι (suc q) ≈ r * ι p → ι L ≤ ι S * r → ι ((L ℕ.* p) / suc q) ≤ ι S * r′
step-lower L S p q {r} {r′} ratio h = cancel q _ _ (≤-trans (≤-reflexive (sym (×1-homo-* ((L ℕ.* p) / suc q) (suc q))))
  (≤-trans (ι-mono (floor-below (L ℕ.* p) q)) (≤-trans (≤-reflexive (×1-homo-* L p))
    (≤-trans (scaleʳ (ι p) (ι-nonneg p) h) (≤-reflexive (regroup (ι S) r r′ (ι p) (ι (suc q)) ratio))))))
  where
  regroup : ∀ s r r′ x y → r′ * y ≈ r * x → s * r * x ≈ s * r′ * y
  regroup s r r′ x y e = trans (*-assoc s r x) (trans (*-congˡ (sym e)) (sym (*-assoc s r′ y)))

-- … and S·r′ ≤ ⌈U·p/(q+1)⌉ from S·r ≤ U.
step-upper : ∀ U S p q {r r′} → r′ * ι (suc q) ≈ r * ι p → ι S * r ≤ ι U → ι S * r′ ≤ ι (ceil (U ℕ.* p) q)
step-upper U S p q {r} {r′} ratio h = cancel q _ _ (≤-trans (≤-reflexive (regroup (ι S) r r′ (ι p) (ι (suc q)) ratio))
  (≤-trans (scaleʳ (ι p) (ι-nonneg p) h) (≤-trans (≤-reflexive (sym (×1-homo-* U p)))
    (≤-trans (ι-mono (ceil-above (U ℕ.* p) q)) (≤-reflexive (×1-homo-* (ceil (U ℕ.* p) q) (suc q)))))))
  where
  regroup : ∀ s r r′ x y → r′ * y ≈ r * x → s * r′ * y ≈ s * r * x
  regroup s r r′ x y e = trans (*-assoc s r′ y) (trans (*-congˡ e) (sym (*-assoc s r x)))

------------------------------------------------------------------------
-- The whole sequence

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM

module Sequence (p q : ℕ → ℕ) (r : ℕ → Carrier) (anchor : r 0 ≈ 1#)
  (ratio : ∀ k → r (suc k) * ι (suc (q k)) ≈ r k * ι (p k)) (S : ℕ) where

  L U : ℕ → ℕ
  L zero = S
  L (suc k) = (L k ℕ.* p k) / suc (q k)
  U zero = S
  U (suc k) = ceil (U k ℕ.* p k) (q k)

  enclosed : ∀ k → ι (L k) ≤ ι S * r k ∧ ι S * r k ≤ ι (U k)
  enclosed zero = ≤-reflexive base , ≤-reflexive (sym base)
    where base = trans (sym (*-identityʳ (ι S))) (*-congˡ (sym anchor))
  enclosed (suc k) = step-lower (L k) S (p k) (q k) (ratio k) (proj₁ (enclosed k)) ,
                     step-upper (U k) S (p k) (q k) (ratio k) (proj₂ (enclosed k))

  -- Normalized bounds on the first K masses, cross-multiplied.
  module _ (K : ℕ) (nonneg : ∀ k → 0# ≤ r k) where
    private
      Σr ΣL ΣU : Carrier
      Σr = sum {K} (λ j → r (toℕ j))
      ΣL = sum {K} (λ j → ι (L (toℕ j)))
      ΣU = sum {K} (λ j → ι (U (toℕ j)))

      Σr-nonneg : 0# ≤ Σr
      Σr-nonneg = ≤-trans (≤-reflexive (sym (CM.sum-replicate-zero K))) (sum-mono {K} {λ _ → 0#} {λ j → r (toℕ j)} (λ j → nonneg (toℕ j)))

      scaleʳ′ : ∀ {x y} z → 0# ≤ z → x ≤ y → x * z ≤ y * z
      scaleʳ′ {x} {y} z z≥0 h = ≤-trans (≤-reflexive (*-comm x z)) (≤-trans (*-mono-nonneg z≥0 h) (≤-reflexive (*-comm z y)))

      -- S·Σ r = Σ S·r.
      spread : ι S * Σr ≈ sum {K} (λ j → ι S * r (toℕ j))
      spread = *-distribˡ-sum {K} (ι S) (λ j → r (toℕ j))

    lower : ∀ k → ι (L k) * Σr ≤ r k * ΣU
    lower k = ≤-trans (scaleʳ′ Σr Σr-nonneg (proj₁ (enclosed k)))
      (≤-trans (≤-reflexive (trans (solve 3 (λ s x y → s :* x :* y := x :* (s :* y)) refl (ι S) (r k) Σr) (*-congˡ spread)))
        (*-mono-nonneg (nonneg k) (sum-mono {K} {λ j → ι S * r (toℕ j)} {λ j → ι (U (toℕ j))} (λ j → proj₂ (enclosed (toℕ j))))))

    upper : ∀ k → r k * ΣL ≤ ι (U k) * Σr
    upper k = ≤-trans (*-mono-nonneg (nonneg k) (sum-mono {K} {λ j → ι (L (toℕ j))} {λ j → ι S * r (toℕ j)} (λ j → proj₁ (enclosed (toℕ j)))))
      (≤-trans (≤-reflexive (trans (*-congˡ (sym spread)) (solve 3 (λ s x y → x :* (s :* y) := s :* x :* y) refl (ι S) (r k) Σr)))
        (scaleʳ′ Σr Σr-nonneg (proj₂ (enclosed k))))

------------------------------------------------------------------------
-- The mode from adjacent ratios

-- If r_{k+1}·(q_k + 1) = r_k·p_k with p_k ≥ q_k + 1 for k < f and
-- p_k ≤ q_k + 1 for k ≥ f (nonnegative masses), then r_k ≤ r_f for all k
-- (`mode`): the masses rise up to f and fall after it.
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl; cong to cong′; sym to sym′; _≡_ to _P≡_)

module Mode (p q : ℕ → ℕ) (r : ℕ → Carrier) (nonneg : ∀ k → 0# ≤ r k)
  (ratio : ∀ k → r (suc k) * ι (suc (q k)) ≈ r k * ι (p k)) (f : ℕ)
  (rising : ∀ k → k ℕ.< f → suc (q k) ℕ.≤ p k) (falling : ∀ k → f ℕ.≤ k → p k ℕ.≤ suc (q k)) where

  private
    up : ∀ k → k ℕ.< f → r k ≤ r (suc k)
    up k k<f = cancel (q k) _ _ (≤-trans (*-mono-nonneg (nonneg k) (ι-mono (rising k k<f)))
      (≤-reflexive (sym ratio′)))
      where ratio′ : r (suc k) * ι (suc (q k)) ≈ r k * ι (p k)
            ratio′ = ratio k

    down : ∀ k → f ℕ.≤ k → r (suc k) ≤ r k
    down k f≤k = cancel (q k) _ _ (≤-trans (≤-reflexive (ratio k)) (*-mono-nonneg (nonneg k) (ι-mono (falling k f≤k))))

    -- Rising part: r_{f−i} ≤ r_f.
    descend : ∀ i → i ℕ.≤ f → r (f ℕ.∸ i) ≤ r f
    descend zero _ = ≤-refl
    descend (suc i) i<f = ≤-trans (≤-trans (up (f ℕ.∸ suc i) k<f) (≤-reflexive (reflexive (cong′ r step)))) (descend i (ℕP.<⇒≤ i<f))
      where
      k<f : f ℕ.∸ suc i ℕ.< f
      k<f = ℕP.∸-monoʳ-< {f} (ℕP.n<1+n i) i<f ⟨ ℕP.<-≤-trans ⟩ ℕP.m∸n≤m f i
        where open import Function.Base using (_⟨_⟩_)
      step : suc (f ℕ.∸ suc i) P≡ f ℕ.∸ i
      step = sym′ (ℕP.+-∸-assoc 1 i<f)

    below : ∀ k → k ℕ.≤ f → r k ≤ r f
    below k k≤f = ≤-trans (≤-reflexive (reflexive (cong′ r (sym′ (ℕP.m∸[m∸n]≡n k≤f))))) (descend (f ℕ.∸ k) (ℕP.m∸n≤m f k))

    -- Falling part: r_{f+i} ≤ r_f.
    above : ∀ i → r (i ℕ.+ f) ≤ r f
    above zero = ≤-refl
    above (suc i) = ≤-trans (down (i ℕ.+ f) (ℕP.m≤n+m f i)) (above i)

  mode : ∀ k → r k ≤ r f
  mode k with ℕP.≤-total k f
  ... | inj₁ k≤f = below k k≤f
  ... | inj₂ f≤k = ≤-trans (≤-reflexive (reflexive (cong′ r (sym′ (ℕP.m∸n+n≡m f≤k))))) (above (k ℕ.∸ f))
