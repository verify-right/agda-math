{-# OPTIONS --safe --without-K #-}
-- Hitting-set moment bounds give rational tail bounds.
--
-- Outcomes ω carry weights μ(ω) ≥ 0; X₁, …, X_k are indicators and
-- X = Σᵢ Xᵢ. Suppose every subset I of indices satisfies
--   E[Π_{i∈I} Xᵢ] ≤ C·Π_{i∈I} pᵢ                         (`Hitting`).
-- Then for b ≥ 0 (b = a − 1 with a ≥ 1)
--   E[Πᵢ (1 + b·Xᵢ)] ≤ C·Πᵢ (1 + b·pᵢ)                      (`product-bound`),
-- by expanding both products over subsets (`expand`) and bounding term by
-- term. Since Πᵢ (1 + b·Xᵢ) = a^X for indicators and a^T·[X ≥ T] ≤ a^X for
-- a ≥ 1, this gives Pr[X ≥ T]·a^T ≤ C·Πᵢ (1 + (a − 1)·pᵢ) (`tail-bound`),
-- with only rational arithmetic (no exp or log). Order-specific constants
-- C_j work the same way through binomial moments (agda-probability
-- `Probability.FactorialMoments.factorial-markov`).
-- Source: Impagliazzo–Kabanets, Constructive proofs of concentration
--   bounds (ECCC TR10-072, 2010); Basu–Hopkins, arXiv:2612.11299, Fact 2.6
--   (finite rational form).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.HittingSet {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Combinatorics.SubsetSums (CommutativeRing.commutativeSemiring R) O using (ΣV; ΣV-cong; ΣV-scale; ΣV-mono; ΣV-+; ΣV-Σ; [_])

import Data.Nat.Properties as NPr
open import Algebra.Properties.CommutativeMonoid.Sum NPr.+-0-commutativeMonoid using () renaming (sum to Σℕ)

ιN : Bool → ℕ
ιN true = 1
ιN false = 0

-- Πᵢ fᵢ.
prod : ∀ {k} → (Fin k → Carrier) → Carrier
prod {zero} f = 1#
prod {suc k} f = f F.zero * prod (λ i → f (F.suc i))

-- Π_{i ∈ I} fᵢ.
sel : ∀ {k} → Vec Bool k → (Fin k → Carrier) → Carrier
sel [] f = 1#
sel (b ∷ I) f = (if b then f F.zero else 1#) * sel I (λ i → f (F.suc i))

-- Πᵢ (1 + yᵢ) = Σ_I Π_{i∈I} yᵢ.
expand : ∀ {k} (y : Fin k → Carrier) → prod (λ i → 1# + y i) ≈ ΣV (λ I → sel I y)
expand {zero} y = refl
expand {suc k} y = trans (*-cong refl (expand (λ i → y (F.suc i))))
  (trans (distribʳ _ 1# (y F.zero)) (trans (+-comm _ _)
    (+-cong (sym (ΣV-scale {k} (y F.zero) (λ I → sel I (λ i → y (F.suc i)))))
      (sym (ΣV-scale {k} 1# (λ I → sel I (λ i → y (F.suc i))))))))

private
  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  -- Π_{i∈I} (b·xᵢ) = Π_{i∈I} b · Π_{i∈I} xᵢ.
  sel-* : ∀ {k} (I : Vec Bool k) (f g : Fin k → Carrier) → sel I (λ i → f i * g i) ≈ sel I f * sel I g
  sel-* [] f g = sym (*-identityˡ 1#)
  sel-* (true ∷ I) f g = trans (*-congˡ (sel-* I _ _)) (arrange _ _ _ _)
    where
    open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
    arrange : ∀ a b x y → a * b * (x * y) ≈ a * x * (b * y)
    arrange a b x y = solve 4 (λ a b x y → a :* b :* (x :* y) := a :* x :* (b :* y)) refl a b x y
  sel-* (false ∷ I) f g = trans (*-congˡ (sel-* I _ _)) (trans (*-identityˡ _) (sym (trans (*-congʳ (*-identityˡ _)) (*-congˡ (*-identityˡ _)))))

  sel-nonneg : ∀ {k} (I : Vec Bool k) (f : Fin k → Carrier) → (∀ i → 0# ≤ f i) → 0# ≤ sel I f
  sel-nonneg [] f h = 0≤1
  sel-nonneg (true ∷ I) f h = mul-nonneg (h F.zero) (sel-nonneg I _ (λ i → h (F.suc i)))
  sel-nonneg (false ∷ I) f h = mul-nonneg 0≤1 (sel-nonneg I _ (λ i → h (F.suc i)))

module _ {m k : ℕ} (μ : Fin m → Carrier) (μ-nonneg : ∀ ω → 0# ≤ μ ω)
  (X : Fin m → Fin k → Bool) (p : Fin k → Carrier) (C : Carrier) where

  E : (Fin m → Carrier) → Carrier
  E f = sum {m} (λ ω → μ ω * f ω)

  Hitting : Set ℓ′
  Hitting = ∀ I → E (λ ω → sel I (λ i → [ X ω i ])) ≤ C * sel I p

  product-bound : (b : Carrier) → 0# ≤ b → Hitting →
    E (λ ω → prod (λ i → 1# + b * [ X ω i ])) ≤ C * prod (λ i → 1# + b * p i)
  product-bound b b≥0 hit = ≤-trans (≤-reflexive lhs) (≤-trans (ΣV-mono term) (≤-reflexive rhs))
    where
    bs : Vec Bool k → Carrier
    bs I = sel I (λ _ → b)
    lhs : E (λ ω → prod (λ i → 1# + b * [ X ω i ])) ≈ ΣV (λ I → bs I * E (λ ω → sel I (λ i → [ X ω i ])))
    lhs = trans (sum-cong-≋ {m} (λ ω → *-congˡ (trans (expand (λ i → b * [ X ω i ])) (ΣV-cong {k} (λ I → sel-* I (λ _ → b) (λ i → [ X ω i ]))))))
      (trans (sum-cong-≋ {m} (λ ω → sym (ΣV-scale {k} (μ ω) (λ I → bs I * sel I (λ i → [ X ω i ])))))
        (trans (sym (ΣV-Σ (λ I ω → μ ω * (bs I * sel I (λ i → [ X ω i ])))))
          (ΣV-cong (λ I → trans (sum-cong-≋ {m} (λ ω → swap (μ ω) (bs I) _)) (sym (*-distribˡ-sum {m} (bs I) _))))))
      where
      open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
      swap : ∀ u v w → u * (v * w) ≈ v * (u * w)
      swap u v w = solve 3 (λ u v w → u :* (v :* w) := v :* (u :* w)) refl u v w
    term : ∀ I → bs I * E (λ ω → sel I (λ i → [ X ω i ])) ≤ C * (bs I * sel I p)
    term I = ≤-trans (*-mono-nonneg (sel-nonneg I (λ _ → b) (λ _ → b≥0)) (hit I))
      (≤-reflexive (trans (sym (*-assoc _ _ _)) (trans (*-congʳ (*-comm _ _)) (*-assoc _ _ _))))
    rhs : ΣV (λ I → C * (bs I * sel I p)) ≈ C * prod (λ i → 1# + b * p i)
    rhs = trans (ΣV-scale {k} C (λ I → bs I * sel I p)) (*-congˡ (sym (trans (expand (λ i → b * p i)) (ΣV-cong {k} (λ I → sel-* I (λ _ → b) p)))))

  -- aᵗ with a = 1 + b.
  pow : Carrier → ℕ → Carrier
  pow a zero = 1#
  pow a (suc t) = a * pow a t

  count : Fin m → ℕ
  count ω = Σℕ {k} (λ i → ιN (X ω i))

  tail-bound : (b : Carrier) → 0# ≤ b → Hitting → ∀ T →
    E (λ ω → [ T ℕ.≤ᵇ count ω ]) * pow (1# + b) T ≤ C * prod (λ i → 1# + b * p i)
  tail-bound b b≥0 hit T = ≤-trans (≤-reflexive scale) (≤-trans (sum-mono m (λ ω → *-mono-nonneg (μ-nonneg ω) (pointwise ω))) (product-bound b b≥0 hit))
    where
    a = 1# + b
    a≥0 : 0# ≤ a
    a≥0 = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono 0≤1 b≥0)
    pow-nonneg : ∀ t → 0# ≤ pow a t
    pow-nonneg zero = 0≤1
    pow-nonneg (suc t) = mul-nonneg a≥0 (pow-nonneg t)
    -- aᵗ ≤ aᵗ⁺ᵈ for a ≥ 1.
    pow-mono : ∀ t d → pow a t ≤ pow a (d ℕ.+ t)
    pow-mono t zero = ≤-refl
    pow-mono t (suc d) = ≤-trans (pow-mono t d) (≤-trans (≤-reflexive (sym (+-identityʳ _)))
      (≤-trans (+-mono ≤-refl (mul-nonneg b≥0 (pow-nonneg (d ℕ.+ t)))) (≤-reflexive (trans (sym (*-identityˡ _) ⟨ +-cong ⟩ refl) (sym (distribʳ _ 1# b))))))
      where
      _⟨_⟩_ : ∀ {x y u v} → x ≈ y → (x ≈ y → u ≈ v → x + u ≈ y + v) → u ≈ v → x + u ≈ y + v
      e₁ ⟨ f ⟩ e₂ = f e₁ e₂
    -- Πᵢ (1 + b[xᵢ]) = a^{#{i : xᵢ}}.
    prod-pow : ∀ {k} (x : Fin k → Bool) → prod (λ i → 1# + b * [ x i ]) ≈ pow a (Σℕ {k} (λ i → ιN (x i)))
    prod-pow {zero} x = refl
    prod-pow {suc k} x with x F.zero
    ... | true = *-cong (+-congˡ (*-identityʳ b)) (prod-pow (λ i → x (F.suc i)))
    ... | false = trans (*-cong (trans (+-congˡ (zeroʳ b)) (+-identityʳ 1#)) (prod-pow (λ i → x (F.suc i)))) (*-identityˡ _)
    pointwise : ∀ ω → [ T ℕ.≤ᵇ count ω ] * pow a T ≤ prod (λ i → 1# + b * [ X ω i ])
    pointwise ω with T ℕ.≤ᵇ count ω in le
    ... | false = ≤-trans (≤-reflexive (zeroˡ _)) (≤-trans (pow-nonneg (count ω)) (≤-reflexive (sym (prod-pow (X ω)))))
    ... | true = ≤-trans (≤-reflexive (*-identityˡ _)) (≤-trans (≤-trans (pow-mono T (count ω ℕ.∸ T))
        (≤-reflexive (reflexive (Relation.Binary.PropositionalEquality.cong (pow a) (Data.Nat.Properties.m∸n+n≡m t≤c)))))
        (≤-reflexive (sym (prod-pow (X ω)))))
      where
      import Relation.Binary.PropositionalEquality
      import Data.Nat.Properties
      t≤c = Data.Nat.Properties.≤ᵇ⇒≤ T (count ω) (Relation.Binary.PropositionalEquality.subst Data.Bool.Base.T (Relation.Binary.PropositionalEquality.sym le) _)
        where import Data.Bool.Base
    sum-mono : ∀ n {f g : Fin n → Carrier} → (∀ i → f i ≤ g i) → sum {n} f ≤ sum {n} g
    sum-mono zero h = ≤-refl
    sum-mono (suc n) h = +-mono (h F.zero) (sum-mono n (λ i → h (F.suc i)))
    scale : E (λ ω → [ T ℕ.≤ᵇ count ω ]) * pow a T ≈ E (λ ω → [ T ℕ.≤ᵇ count ω ] * pow a T)
    scale = trans (*-comm _ _) (trans (*-distribˡ-sum {m} (pow a T) _) (sum-cong-≋ {m} (λ ω → trans (*-comm _ _) (*-assoc _ _ _))))
