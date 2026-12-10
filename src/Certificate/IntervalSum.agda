{-# OPTIONS --safe --without-K #-}
-- Enclosures of signed linear combinations, and a checker.
--
-- Suppose each unknown xᵢ is enclosed at scale K: loᵢ ≤ K·xᵢ ≤ hiᵢ
-- (`Enclosed`). For coefficients aᵢ of either sign, aᵢ·loᵢ and aᵢ·hiᵢ
-- bound aᵢ·K·xᵢ, in the order given by the sign of aᵢ (`low`, `high`).
-- Summing, Σ low ≤ K·Σ aᵢxᵢ ≤ Σ high (`combination-sound`); with all
-- aᵢ = 1 this is the enclosure of the sum (`sum-sound`). The checker
-- `check` compares Σ low and Σ high with target bounds L and U using a
-- decision procedure for ≤, and an accepted check yields
-- L ≤ K·Σ aᵢxᵢ ≤ U (`check-sound`). Data validation (the boolean check)
-- and the semantic hypothesis (`Enclosed`) are kept separate; an empty
-- enclosure (lo > hi) is harmless because no x satisfies it.
-- Provenance:
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/PairCeiling/RowCert.lean, `sumLo`, `sumHi`,
--   `sums_sound`, `checkRows`, `cert_of_checkRows`;
--   zeta23/Zeta23/PairCeiling/NumericCert.lean, `EnclOK`
--   (generalization: signed coefficients and any ordered commutative
--   ring; the near-CUE row test itself is not ported).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does)
open import Probability.Order using (Ordered)
module Certificate.IntervalSum {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (_≤?_ : ∀ x y → Dec (Ordered._≤_ O x y)) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Empty using (⊥-elim)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_)

-- lo ≤ K·x ≤ hi.
Enclosed : Carrier → Carrier → Carrier → Carrier → Set ℓ′
Enclosed K x lo hi = lo ≤ K * x × K * x ≤ hi

private
  neg-anti : ∀ {x y} → x ≤ y → - y ≤ - x
  neg-anti {x} {y} h = ≤-trans (≤-reflexive (solve 2 (λ x y → :- y := x :+ (:- x :+ :- y)) refl x y))
    (≤-trans (+-mono h ≤-refl) (≤-reflexive (solve 2 (λ x y → y :+ (:- x :+ :- y) := :- x) refl x y)))

  -- Multiplying by a ≤ 0 reverses inequalities.
  *-anti : ∀ {a x y} → a ≤ 0# → x ≤ y → a * y ≤ a * x
  *-anti {a} {x} {y} a≤0 x≤y = ≤-trans (≤-reflexive (solve 2 (λ a y → a :* y := :- ((:- a) :* y)) refl a y))
    (≤-trans (neg-anti (*-mono-nonneg (≤-trans (≤-reflexive (sym (trans (sym (+-identityʳ (- 0#))) (-‿inverseˡ 0#)))) (neg-anti a≤0)) x≤y))
      (≤-reflexive (solve 2 (λ a x → :- ((:- a) :* x) := a :* x) refl a x)))

-- Lower and upper bounds of a·K·x from the enclosure, by the sign of a.
low high : Carrier → Carrier → Carrier → Carrier
low a lo hi with 0# ≤? a
... | yes _ = a * lo
... | no _ = a * hi
high a lo hi with 0# ≤? a
... | yes _ = a * hi
... | no _ = a * lo

module _ (total : ∀ x y → x ≤ y ⊎ y ≤ x) where

  private
    nonpos : ∀ {a} → ¬ (0# ≤ a) → a ≤ 0#
    nonpos {a} h with total a 0#
    ... | inj₁ a≤0 = a≤0
    ... | inj₂ 0≤a = ⊥-elim (h 0≤a)

  term-sound : ∀ {K x lo hi} a → Enclosed K x lo hi → low a lo hi ≤ a * (K * x) × a * (K * x) ≤ high a lo hi
  term-sound a (lo≤ , ≤hi) with 0# ≤? a
  ... | yes a≥0 = *-mono-nonneg a≥0 lo≤ , *-mono-nonneg a≥0 ≤hi
  ... | no a≱0 = *-anti (nonpos a≱0) ≤hi , *-anti (nonpos a≱0) lo≤

  -- Σ low ≤ K · Σ aᵢxᵢ ≤ Σ high.
  combination-sound : ∀ {n} K (a x lo hi : Fin n → Carrier) → (∀ i → Enclosed K (x i) (lo i) (hi i)) →
    sum (λ i → low (a i) (lo i) (hi i)) ≤ K * sum (λ i → a i * x i) ×
    K * sum (λ i → a i * x i) ≤ sum (λ i → high (a i) (lo i) (hi i))
  combination-sound K a x lo hi enc =
    ≤-trans (sum-mono (λ i → proj₁ (term-sound (a i) (enc i)))) (≤-reflexive (sym scaled)) ,
    ≤-trans (≤-reflexive scaled) (sum-mono (λ i → proj₂ (term-sound (a i) (enc i))))
    where
    scaled : K * sum (λ i → a i * x i) ≈ sum (λ i → a i * (K * x i))
    scaled = trans (*-distribˡ-sum K (λ i → a i * x i))
      (sum-cong-≋ (λ i → solve 3 (λ k a x → k :* (a :* x) := a :* (k :* x)) refl K (a i) (x i)))

  -- With all coefficients 1: the enclosure of K · Σ xᵢ.
  sum-sound : ∀ {n} K (x lo hi : Fin n → Carrier) → (∀ i → Enclosed K (x i) (lo i) (hi i)) →
    sum (λ i → low 1# (lo i) (hi i)) ≤ K * sum (λ i → 1# * x i) ×
    K * sum (λ i → 1# * x i) ≤ sum (λ i → high 1# (lo i) (hi i))
  sum-sound K x lo hi = combination-sound K (λ _ → 1#) x lo hi

  -- The checker: accept when L ≤ Σ low and Σ high ≤ U.
  check : ∀ {n} (a lo hi : Fin n → Carrier) (L U : Carrier) → Bool
  check a lo hi L U = does (L ≤? sum (λ i → low (a i) (lo i) (hi i))) ∧ does (sum (λ i → high (a i) (lo i) (hi i)) ≤? U)

  check-sound : ∀ {n} K (a x lo hi : Fin n → Carrier) L U → check a lo hi L U ≡ true →
    (∀ i → Enclosed K (x i) (lo i) (hi i)) → L ≤ K * sum (λ i → a i * x i) × K * sum (λ i → a i * x i) ≤ U
  check-sound K a x lo hi L U accepted enc
    with L ≤? sum (λ i → low (a i) (lo i) (hi i)) | sum (λ i → high (a i) (lo i) (hi i)) ≤? U
  ... | yes L≤ | yes ≤U = ≤-trans L≤ (proj₁ (combination-sound K a x lo hi enc)) , ≤-trans (proj₂ (combination-sound K a x lo hi enc)) ≤U
  check-sound K a x lo hi L U () enc | yes _ | no _
  check-sound K a x lo hi L U () enc | no _ | _
