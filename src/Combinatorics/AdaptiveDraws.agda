{-# OPTIONS --safe --without-K #-}
-- Retry loops with history-dependent acceptance.
--
-- A sampler draws x ∈ Fin N from a law P h that may depend on the history
-- h of earlier draws (newest first), rejects it when rej h x, and stops at
-- the first acceptance or after K draws. Nothing is assumed about
-- independence between draws. With weights in an ordered commutative
-- semiring:
--   fail K h   — mass of K consecutive rejections from history h,
--   law K h y  — mass of "the first accepted output is y",
--   used K h   — expected number of draws.
-- Results:
--   * `conservation`: if every P h has total mass 1, then
--       Σ_y law K h y + fail K h = 1;
--     so, conditioned on success, the output has law law K h y/(1 − fail K h);
--   * `fail-bound`: if every step rejects with mass ≤ β, fail K h ≤ β^K;
--   * `used-bound`: then also used K h ≤ 1 + β + … + β^(K−1).
-- With P h = P and rej h = rej independent of h these are the laws of
-- `Combinatorics.IndependentDraws` ((1 − p)^K, Σ_{j<K} (1 − p)^j).
-- Source: ePrint 2025/1332, Sections 2–3 (retries); ePrint 2026/2880,
--   Section 5.1, Theorem 6 (rank-based rejection with history-dependent
--   acceptance).
open import Algebra.Bundles using (CommutativeSemiring)
open import Probability.Order using (Ordered)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List)
open import Data.Bool.Base using (Bool)
module Combinatorics.AdaptiveDraws {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) (O : Ordered R ℓ′)
  {N : ℕ} (P : List (Fin N) → Fin N → CommutativeSemiring.Carrier R)
  (rej : List (Fin N) → Fin N → Bool) where

open CommutativeSemiring R
open Ordered O
open import Data.Nat.Base using (zero; suc)
open import Data.List.Base using (_∷_)
open import Data.Bool.Base using (true; false; if_then_else_; not)
open import Relation.Binary.Reasoning.Setoid setoid
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Ring.NaturalSolver R using (solve; _:=_; _:+_; _:*_; con)

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

-- Mass of K rejections in a row.
fail : ℕ → List (Fin N) → Carrier
fail zero h = 1#
fail (suc K) h = sum {N} (λ x → P h x * [ rej h x ] * fail K (x ∷ h))

-- Mass of "the first accepted output is y".
law : ℕ → List (Fin N) → Fin N → Carrier
law zero h y = 0#
law (suc K) h y = P h y * [ not (rej h y) ] + sum {N} (λ x → P h x * [ rej h x ] * law K (x ∷ h) y)

-- Expected number of draws.
used : ℕ → List (Fin N) → Carrier
used zero h = 0#
used (suc K) h = 1# + sum {N} (λ x → P h x * [ rej h x ] * used K (x ∷ h))

private
  Σ-cong : ∀ {f g : Fin N → Carrier} → (∀ x → f x ≈ g x) → sum {N} f ≈ sum g
  Σ-cong e = sum-cong-≋ {N} e

  split : ∀ b → [ not b ] + [ b ] ≈ 1#
  split true = +-identityˡ 1#
  split false = +-identityʳ 1#

------------------------------------------------------------------------
-- Conservation of mass.

conservation : (∀ h → sum {N} (P h) ≈ 1#) → ∀ K h → sum {N} (law K h) + fail K h ≈ 1#
conservation total zero h = trans (+-congʳ (sum-zero N)) (+-identityˡ 1#)
  where
  sum-zero : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zero zero = refl
  sum-zero (suc n) = trans (+-identityˡ _) (sum-zero n)
conservation total (suc K) h = begin
  sum {N} (λ y → P h y * [ not (rej h y) ] + sum {N} (λ x → P h x * [ rej h x ] * law K (x ∷ h) y))
    + sum {N} (λ x → P h x * [ rej h x ] * fail K (x ∷ h))
    ≈⟨ +-congʳ (∑-distrib-+ {N} _ _) ⟩
  (A + B) + F
    ≈⟨ +-congʳ (+-congˡ swap) ⟩
  (A + sum {N} (λ x → P h x * [ rej h x ] * sum {N} (law K (x ∷ h)))) + F
    ≈⟨ +-assoc A _ F ⟩
  A + (sum {N} (λ x → P h x * [ rej h x ] * sum {N} (law K (x ∷ h))) + F)
    ≈⟨ +-congˡ (sym (∑-distrib-+ {N} _ _)) ⟩
  A + sum {N} (λ x → P h x * [ rej h x ] * sum {N} (law K (x ∷ h)) + P h x * [ rej h x ] * fail K (x ∷ h))
    ≈⟨ +-congˡ (Σ-cong (λ x → trans (sym (distribˡ (P h x * [ rej h x ]) _ _))
         (trans (*-congˡ (conservation total K (x ∷ h))) (*-identityʳ _)))) ⟩
  A + sum {N} (λ x → P h x * [ rej h x ])
    ≈⟨ sym (∑-distrib-+ {N} _ _) ⟩
  sum {N} (λ x → P h x * [ not (rej h x) ] + P h x * [ rej h x ])
    ≈⟨ Σ-cong (λ x → trans (sym (distribˡ (P h x) _ _)) (trans (*-congˡ (split (rej h x))) (*-identityʳ _))) ⟩
  sum {N} (P h)
    ≈⟨ total h ⟩
  1# ∎
  where
  A = sum {N} (λ y → P h y * [ not (rej h y) ])
  B = sum {N} (λ y → sum {N} (λ x → P h x * [ rej h x ] * law K (x ∷ h) y))
  F = sum {N} (λ x → P h x * [ rej h x ] * fail K (x ∷ h))
  swap : B ≈ sum {N} (λ x → P h x * [ rej h x ] * sum {N} (law K (x ∷ h)))
  swap = trans (Algebra.Properties.CommutativeMonoid.Sum.∑-comm +-commutativeMonoid {N} {N} (λ y x → P h x * [ rej h x ] * law K (x ∷ h) y))
    (Σ-cong (λ x → sym (*-distribˡ-sum {N} (P h x * [ rej h x ]) (law K (x ∷ h)))))
    where import Algebra.Properties.CommutativeMonoid.Sum

------------------------------------------------------------------------
-- Bounds from a uniform bound on the rejection mass.

module Bounds (P-nonneg : ∀ h x → 0# ≤ P h x) (β : Carrier) (β-nonneg : 0# ≤ β)
  (reject : ∀ h → sum {N} (λ x → P h x * [ rej h x ]) ≤ β) where

  private
    ≤-refl′ : ∀ {x} → x ≤ x
    ≤-refl′ = ≤-reflexive refl

    ind-nonneg : ∀ b → 0# ≤ [ b ]
    ind-nonneg true = 0≤1
    ind-nonneg false = ≤-refl′

    mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
    mul-nonneg {x} {y} 0≤x 0≤y = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg 0≤x 0≤y)

    weight-nonneg : ∀ h x → 0# ≤ P h x * [ rej h x ]
    weight-nonneg h x = mul-nonneg (P-nonneg h x) (ind-nonneg (rej h x))

    sum-mono : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≤ g i) → sum {n} f ≤ sum g
    sum-mono {zero} h = ≤-refl′
    sum-mono {suc n} h = +-mono (h Data.Fin.Base.zero) (sum-mono (λ i → h (Data.Fin.Base.suc i)))
      where import Data.Fin.Base

    sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum {n} f
    sum-nonneg {zero} h = ≤-refl′
    sum-nonneg {suc n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h Data.Fin.Base.zero) (sum-nonneg (λ i → h (Data.Fin.Base.suc i))))
      where import Data.Fin.Base

    -- Σ_x w x · g x ≤ (Σ w)·b when 0 ≤ g ≤ b pointwise.
    weighted : ∀ h (g : Fin N → Carrier) b → 0# ≤ b → (∀ x → g x ≤ b) → sum {N} (λ x → P h x * [ rej h x ] * g x) ≤ β * b
    weighted h g b 0≤b g≤b = ≤-trans (sum-mono (λ x → *-mono-nonneg (weight-nonneg h x) (g≤b x)))
      (≤-trans (≤-reflexive (trans (Σ-cong (λ x → *-comm _ b)) (sym (*-distribˡ-sum {N} b _))))
        (≤-trans (*-mono-nonneg 0≤b (reject h)) (≤-reflexive (*-comm b β))))

  fail-nonneg : ∀ K h → 0# ≤ fail K h
  fail-nonneg zero h = 0≤1
  fail-nonneg (suc K) h = sum-nonneg (λ x → mul-nonneg (weight-nonneg h x) (fail-nonneg K (x ∷ h)))

  pow-nonneg : ∀ K → 0# ≤ β ^ K
  pow-nonneg zero = 0≤1
  pow-nonneg (suc K) = mul-nonneg β-nonneg (pow-nonneg K)

  fail-bound : ∀ K h → fail K h ≤ β ^ K
  fail-bound zero h = ≤-refl′
  fail-bound (suc K) h = weighted h (λ x → fail K (x ∷ h)) (β ^ K) (pow-nonneg K) (λ x → fail-bound K (x ∷ h))

  -- 1 + β + … + β^(K−1).
  geometric : ℕ → Carrier
  geometric zero = 0#
  geometric (suc K) = 1# + β * geometric K

  geometric-nonneg : ∀ K → 0# ≤ geometric K
  geometric-nonneg zero = ≤-refl′
  geometric-nonneg (suc K) = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono 0≤1 (mul-nonneg β-nonneg (geometric-nonneg K)))

  used-bound : ∀ K h → used K h ≤ geometric K
  used-bound zero h = ≤-refl′
  used-bound (suc K) h = +-mono ≤-refl′ (weighted h (λ x → used K (x ∷ h)) (geometric K) (geometric-nonneg K) (λ x → used-bound K (x ∷ h)))

------------------------------------------------------------------------
-- Independent draws: exact expected count and output law.

module Independent (P₀ : Fin N → Carrier) (r₀ : Fin N → Bool)
  (P-const : ∀ h x → P h x ≈ P₀ x) (rej-const : ∀ h x → rej h x PE.≡ r₀ x) where

  -- Rejection mass q = Σ_x P₀ x·[r₀ x].
  q : Carrier
  q = sum {N} (λ x → P₀ x * [ r₀ x ])

  -- G′ K = 1 + q + … + q^(K−1).
  G′ : ℕ → Carrier
  G′ zero = 0#
  G′ (suc K) = 1# + q * G′ K

  private
    step : ∀ h (g : List (Fin N) → Carrier) c → (∀ h′ → g h′ ≈ c) → sum {N} (λ x → P h x * [ rej h x ] * g (x ∷ h)) ≈ q * c
    step h g c e = trans (Σ-cong (λ x → *-cong (*-cong (P-const h x) (reflexive (PE.cong [_] (rej-const h x)))) (e (x ∷ h))))
      (sym (*-distribʳ-sum {N} c (λ x → P₀ x * [ r₀ x ])))

  -- The expected number of draws is G′ K.
  used-exact : ∀ K h → used K h ≈ G′ K
  used-exact zero h = refl
  used-exact (suc K) h = +-congˡ (step h (used K) (G′ K) (used-exact K))

  -- The first accepted output is y with mass P₀ y·[accept y]·G′ K.
  law-exact : ∀ K h y → law K h y ≈ P₀ y * [ not (r₀ y) ] * G′ K
  law-exact zero h y = sym (zeroʳ _)
  law-exact (suc K) h y = begin
    P h y * [ not (rej h y) ] + sum {N} (λ x → P h x * [ rej h x ] * law K (x ∷ h) y)
      ≈⟨ +-cong (*-cong (P-const h y) (reflexive (PE.cong (λ b → [ not b ]) (rej-const h y)))) (step h (λ h′ → law K h′ y) _ (λ h′ → law-exact K h′ y)) ⟩
    a + q * (a * G′ K)
      ≈⟨ solve 3 (λ a q g → a :+ q :* (a :* g) := a :* (con 1 :+ q :* g)) refl a q (G′ K) ⟩
    a * (1# + q * G′ K) ∎
    where a = P₀ y * [ not (r₀ y) ]
