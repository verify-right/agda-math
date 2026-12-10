{-# OPTIONS --safe --without-K #-}
-- Collision probability, maximum mass and guessing.
--
-- For a weight vector p (p ≥ 0, Σ p = 1) put C(p) = Σ p² (`collision`).
-- Over an ordered commutative ring with nonnegative squares:
--   * if p ≤ m pointwise then C(p) ≤ m              (`collision-≤-max`);
--   * p(x)² ≤ C(p) for every x, so M² ≤ C           (`point-≤-collision`);
--   * for an indicator s (s² = s) covering the support (p = p·s):
--     (Σ p s)² ≤ (Σ s)·C(p); with s the support, 1 ≤ |supp p|·C(p), and
--     for an event A, Pr[A]² ≤ |A ∩ supp p|·C(p)     (`event-collision`).
-- For a joint weight J(x, h) with history weights w(h) = Σ_x J(x, h):
--   * a guess g : H → X succeeds with Σ_h J(g h, h); the per-row maximiser
--     (`best`, needs a total order) is optimal: every guess, and every
--     row-wise bound, is at most Σ_h max_x J(x, h) = Guess (`guess-optimal`);
--   * row collisions satisfy Σ_x J(x,h)² ≤ max_x J(x,h)·w(h)
--     (`row-collision`), i.e. Col(X|H) ≤ Guess(X|H) after dividing by w(h);
--   * Guess(X|H) ≤ |H|·M when J(x, h) ≤ M          (`guess-≤`);
--   * with normalised row values r_h ≤ … and k_h ≥ r_h²,
--     (Σ w r)² ≤ (Σ w)·Σ w k                       (`guess-squared`),
--     which is Guess² ≤ Col for r_h = max/w(h), k_h = row collision/w(h).
-- These are min-entropy-style bounds with exact thresholds, not Shannon
-- entropy bounds.
-- Related source: pfr 33488bf, PFR/ForMathlib/Entropy/Basic.lean,
--   `prob_ge_exp_neg_entropy` (a point mass bounded through entropy);
--   PFR/Main.lean, `IsUniform.measureReal_preimage_sub_zero`. The finite
--   collision forms here are derived counterparts, not ports.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.Collision {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x)) where

open CommutativeRing R
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋)
open import Algebra.OrderedSums R O square-nonneg using (cauchy-schwarz; weighted-cauchy)
open import Relation.Binary.Reasoning.Setoid setoid using () renaming (begin_ to beginE_)

private
  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {zero} h = ≤-refl
  sum-nonneg {suc n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h Fin.zero) (sum-nonneg (λ i → h (Fin.suc i))))

  -- One nonnegative term is at most the whole sum.
  term-≤ : ∀ {n} (f : Fin n → Carrier) → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ sum f
  term-≤ {suc n} f h Fin.zero = ≤-trans (≤-reflexive (sym (+-identityʳ _))) (+-mono ≤-refl (sum-nonneg (λ i → h (Fin.suc i))))
  term-≤ {suc n} f h (Fin.suc i) = ≤-trans (term-≤ (λ j → f (Fin.suc j)) (λ j → h (Fin.suc j)) i)
    (≤-trans (≤-reflexive (sym (+-identityˡ _))) (+-mono (h Fin.zero) ≤-refl))

  Σ-const : ∀ {n} m (f : Fin n → Carrier) → sum (λ i → f i * m) ≈ sum f * m
  Σ-const {n} m f = trans (sum-cong-≋ {n} (λ i → *-comm (f i) m)) (trans (sym (*-distribˡ-sum {n} m f)) (*-comm m _))

collision : ∀ {n} → (Fin n → Carrier) → Carrier
collision p = sum (λ i → p i * p i)

module _ {n : ℕ} (p : Fin n → Carrier) (p-nonneg : ∀ i → 0# ≤ p i) where

  collision-≤-max : (m : Carrier) → (∀ i → p i ≤ m) → sum p ≈ 1# → collision p ≤ m
  collision-≤-max m bound total = ≤-trans (sum-mono {n} (λ i → *-mono-nonneg (p-nonneg i) (bound i)))
    (≤-reflexive (trans (Σ-const m p) (trans (*-congʳ total) (*-identityˡ m))))

  point-≤-collision : ∀ i → p i * p i ≤ collision p
  point-≤-collision = term-≤ (λ i → p i * p i) (λ i → square-nonneg (p i))

  -- (Σ p s)² ≤ (Σ s)·C(p) for an indicator s.
  event-collision : (s : Fin n → Carrier) → (∀ i → s i * s i ≈ s i) →
    sum (λ i → p i * s i) * sum (λ i → p i * s i) ≤ sum s * collision p
  event-collision s idem = ≤-trans (≤-reflexive (*-cong swap swap))
    (≤-trans (cauchy-schwarz s p) (≤-reflexive (*-congʳ (sum-cong-≋ {n} idem))))
    where
    swap : sum (λ i → p i * s i) ≈ sum (λ i → s i * p i)
    swap = sum-cong-≋ {n} (λ i → *-comm (p i) (s i))

------------------------------------------------------------------------
-- Guessing from a history

module Guess {X H : ℕ} (J : Fin X → Fin H → Carrier) (J-nonneg : ∀ x h → 0# ≤ J x h) where

  w : Fin H → Carrier
  w h = sum (λ x → J x h)

  success : (Fin H → Fin X) → Carrier
  success g = sum (λ h → J (g h) h)

  -- Any row-wise upper bounds m_h bound every guess.
  guess-optimal : (m : Fin H → Carrier) → (∀ x h → J x h ≤ m h) → ∀ g → success g ≤ sum m
  guess-optimal m bound g = sum-mono {H} (λ h → bound (g h) h)

  -- Σ_x J(x,h)² ≤ m_h·w(h) when J(·, h) ≤ m_h.
  row-collision : (m : Fin H → Carrier) → (∀ x h → J x h ≤ m h) → ∀ h → sum (λ x → J x h * J x h) ≤ m h * w h
  row-collision m bound h = ≤-trans (sum-mono {X} (λ x → *-mono-nonneg (J-nonneg x h) (bound x h)))
    (≤-reflexive (trans (Σ-const (m h) (λ x → J x h)) (*-comm _ (m h))))

  guess-≤ : (M : Carrier) → (∀ x h → J x h ≤ M) → (m : Fin H → Carrier) → (∀ h → (∀ x → J x h ≤ m h) → m h ≤ M) →
    (∀ x h → J x h ≤ m h) → sum m ≤ sum (λ (_ : Fin H) → M)
  guess-≤ M bound m tight rows = sum-mono {H} (λ h → tight h (λ x → rows x h))

  -- (Σ w r)² ≤ (Σ w)·Σ w k when r_h² ≤ k_h.
  guess-squared : (r k : Fin H → Carrier) → (∀ h → r h * r h ≤ k h) →
    sum (λ h → w h * r h) * sum (λ h → w h * r h) ≤ sum w * sum (λ h → w h * k h)
  guess-squared r k rk = ≤-trans (weighted-cauchy w r (λ h → sum-nonneg (λ x → J-nonneg x h)))
    (*-mono-nonneg (sum-nonneg (λ h → sum-nonneg (λ x → J-nonneg x h)))
      (sum-mono {H} (λ h → *-mono-nonneg (sum-nonneg (λ x → J-nonneg x h)) (rk h))))

------------------------------------------------------------------------
-- The maximising guess, for a total order

module Best (total : ∀ a b → a ≤ b ⊎ b ≤ a) where

  -- An index of a largest entry of a nonempty vector.
  argmax : ∀ {k} (f : Fin (suc k) → Carrier) → Σ (Fin (suc k)) λ i → ∀ j → f j ≤ f i
  argmax {zero} f = Fin.zero , λ { Fin.zero → ≤-refl }
  argmax {suc k} f with argmax (λ j → f (Fin.suc j))
  ... | (i , big) with total (f Fin.zero) (f (Fin.suc i))
  ...   | inj₁ le = Fin.suc i , λ { Fin.zero → le ; (Fin.suc j) → big j }
  ...   | inj₂ ge = Fin.zero , λ { Fin.zero → ≤-refl ; (Fin.suc j) → ≤-trans (big j) ge }

  module _ {X H : ℕ} (J : Fin (suc X) → Fin H → Carrier) (J-nonneg : ∀ x h → 0# ≤ J x h) where
    open Guess J J-nonneg using (success; guess-optimal)

    -- Guess the most likely value in each row.
    best : Fin H → Fin (suc X)
    best h = proj₁ (argmax (λ x → J x h))

    -- No guess does better: Guess(X|H) = success best.
    best-optimal : ∀ g → success g ≤ success best
    best-optimal = guess-optimal (λ h → J (best h) h) (λ x h → proj₂ (argmax (λ x′ → J x′ h)) x)
