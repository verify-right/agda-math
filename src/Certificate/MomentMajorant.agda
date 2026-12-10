{-# OPTIONS --safe --without-K #-}
-- Event bounds from a pointwise polynomial majorant and moment intervals.
--
-- Outcomes ω ∈ Fin N carry weights w(ω) ≥ 0 (not necessarily normalized)
-- and features T(ω) in a finite domain Fin M. Basis functions φⱼ on
-- Fin M, coefficients aⱼ of either sign and d with
--   d·[B ω] ≤ Σⱼ aⱼ φⱼ(T ω)     for every outcome           (`Majorant`)
-- and moment enclosures lⱼ ≤ Σ_ω w(ω) φⱼ(T ω) ≤ uⱼ give
--   d · Σ_ω w(ω)[B ω] ≤ Σ_{aⱼ ≥ 0} aⱼuⱼ + Σ_{aⱼ < 0} aⱼlⱼ     (`event-bound`).
-- The majorant may be checked over the finite feature domain instead:
-- if B ω implies b(T ω) and d·[b t] ≤ Σⱼ aⱼφⱼ(t) for all t ∈ Fin M
-- (decided by `check-domain`), the pointwise hypothesis follows
-- (`domain-sound`). Soundness does not say the certificate is sharp.
-- Reference: D. Bertsimas, I. Popescu, Optimal inequalities in probability
--   theory: a convex optimization approach, SIAM J. Optim. 15(3) (2005),
--   Section 2 (finite constructive specialization of the dual bound).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Relation.Nullary using (Dec)
open import Data.Sum.Base using (_⊎_)
module Certificate.MomentMajorant {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (_≤?_ : ∀ x y → Dec (Ordered._≤_ O x y))
  (total : ∀ x y → Ordered._≤_ O x y ⊎ Ordered._≤_ O y x) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (all?)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid using (begin_; step-≈-⟩; step-≈-⟨; _∎)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Certificate.IntervalSum R O _≤?_ using (Enclosed; high; combination-sound)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

module _ {N M J : ℕ} (w : Fin N → Carrier) (w-nonneg : ∀ ω → 0# ≤ w ω)
  (T : Fin N → Fin M) (B : Fin N → Bool)
  (φ : Fin J → Fin M → Carrier) (a : Fin J → Carrier) (d : Carrier) where

  -- Σⱼ aⱼ φⱼ(t).
  poly : Fin M → Carrier
  poly t = sum (λ j → a j * φ j t)

  Majorant : Set ℓ′
  Majorant = ∀ ω → d * [ B ω ] ≤ poly (T ω)

  moment : Fin J → Carrier
  moment j = sum (λ ω → w ω * φ j (T ω))

  private
    Σ-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
    Σ-cong {n} {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

    -- Σ_ω w(ω)·poly(T ω) = Σⱼ aⱼ·moment j.
    exchange : sum (λ ω → w ω * poly (T ω)) ≈ sum (λ j → a j * moment j)
    exchange = begin
      sum (λ ω → w ω * poly (T ω))
        ≈⟨ Σ-cong (λ ω → *-distribˡ-sum (w ω) (λ j → a j * φ j (T ω))) ⟩
      sum (λ ω → sum (λ j → w ω * (a j * φ j (T ω))))
        ≈⟨ CM.∑-comm {N} {J} (λ ω j → w ω * (a j * φ j (T ω))) ⟩
      sum (λ j → sum (λ ω → w ω * (a j * φ j (T ω))))
        ≈⟨ Σ-cong (λ j → trans (Σ-cong (λ ω → solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl (w ω) (a j) (φ j (T ω)))) (sym (*-distribˡ-sum (a j) (λ ω → w ω * φ j (T ω))))) ⟩
      sum (λ j → a j * moment j) ∎

  event-bound : Majorant → ∀ (l u : Fin J → Carrier) → (∀ j → Enclosed 1# (moment j) (l j) (u j)) →
    d * sum (λ ω → w ω * [ B ω ]) ≤ sum (λ j → high (a j) (l j) (u j))
  event-bound maj l u enc = ≤-trans (≤-reflexive (*-distribˡ-sum d (λ ω → w ω * [ B ω ])))
    (≤-trans (sum-mono (λ ω → ≤-trans (≤-reflexive (solve 3 (λ d x b → d :* (x :* b) := x :* (d :* b)) refl d (w ω) [ B ω ])) (*-mono-nonneg (w-nonneg ω) (maj ω))))
    (≤-trans (≤-reflexive exchange) (≤-trans (≤-reflexive (sym (*-identityˡ _))) (proj₂ (combination-sound total 1# a moment l u enc)))))

  -- Checking the majorant on the finite feature domain.
  check-domain : (b : Fin M → Bool) → Bool
  check-domain b = does (all? (λ t → (d * [ b t ]) ≤? poly t))

  domain-sound : (b : Fin M → Bool) → (∀ ω → B ω ≡ true → b (T ω) ≡ true) → (0# ≤ d) →
    check-domain b ≡ true → Majorant
  domain-sound b implies d≥0 ok ω with all? (λ t → (d * [ b t ]) ≤? poly t)
  ... | yes all-ok = ≤-trans (*-mono-nonneg d≥0 (indicator (B ω) (b (T ω)) (implies ω))) (all-ok (T ω))
    where
    indicator : ∀ x y → (x ≡ true → y ≡ true) → [ x ] ≤ [ y ]
    indicator false false _ = ≤-refl
    indicator false true _ = 0≤1
    indicator true y h with h P.refl
    ... | P.refl = ≤-refl
