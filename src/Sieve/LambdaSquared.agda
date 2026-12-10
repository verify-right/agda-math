{-# OPTIONS --safe --without-K #-}
-- The Selberg Λ² majorant for binary events.
--
-- Let x ∈ {0,1}ᵏ record which of k events occur, and for S ⊆ {1..k}
-- (a bit vector) let X_S(x) = ∏_{i∈S} xᵢ, the indicator that all events
-- of S occur. Then X_S·X_T = X_{S∪T} (`product-union`). For any weights
-- λ_S,
--   (Σ_S λ_S X_S)² = Σ_{S,T} λ_S λ_T X_{S∪T}      (`square-expand`),
-- and at x = 0 the sum Σ_S λ_S X_S(0) is λ_∅ (`at-zero`). In an ordered
-- commutative ring with λ_∅ = 1, the indicator of "no event occurs" is
-- at most (Σ_S λ_S X_S)² pointwise (`majorant`). Averaging over a
-- nonnegative weight w on samples ω with event vectors x(ω):
--   Pr[no event] ≤ Σ_{S,T} λ_S λ_T m(S ∪ T),  m(U) = E[X_U]  (`sieve-bound`).
-- Only the joint moments m(U) enter; no independence is assumed.
-- Provenance: finite probabilistic form of Selberg's upper-bound sieve;
--   Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/NumberTheory/SelbergSieve.lean, `BoundingSieve.lambdaSquared`,
--   `BoundingSieve.upperMoebius_lambdaSquared`,
--   `BoundingSieve.siftedSum_le_sum_of_upperMoebius` (related result:
--   events in place of divisibility by primes, joint moments in place of
--   multiplicative densities).
-- Reference: H. Halberstam, H.-E. Richert, Sieve Methods, Academic Press,
--   1974, Chapter 3.
open import Algebra.Bundles using (CommutativeRing)
import Probability.Order
module Sieve.LambdaSquared {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; replicate)
open import Relation.Binary.Reasoning.Setoid setoid
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Bits.Walsh R using (Bits; Σ; Σ-cong; Σ-+; Σ-*ˡ)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

indicator : Bool → Carrier
indicator true = 1#
indicator false = 0#

-- X_S(x) = ∏_{i∈S} xᵢ.
X : ∀ {k} → Bits k → Bits k → Carrier
X [] [] = 1#
X (false ∷ S) (b ∷ x) = X S x
X (true ∷ S) (b ∷ x) = indicator b * X S x

_∪_ : ∀ {k} → Bits k → Bits k → Bits k
_∪_ = zipWith _∨_

empty : ∀ {k} → Bits k
empty = replicate _ false

private
  idempotent : ∀ b → indicator b * indicator b ≈ indicator b
  idempotent true = *-identityˡ 1#
  idempotent false = zeroˡ 0#

  swap-middle : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
  swap-middle = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl

product-union : ∀ {k} (S T x : Bits k) → X S x * X T x ≈ X (S ∪ T) x
product-union [] [] [] = *-identityˡ 1#
product-union (false ∷ S) (false ∷ T) (b ∷ x) = product-union S T x
product-union (false ∷ S) (true ∷ T) (b ∷ x) = trans (*-comm _ _) (trans (*-assoc _ _ _) (*-congˡ (trans (*-comm _ _) (product-union S T x))))
product-union (true ∷ S) (false ∷ T) (b ∷ x) = trans (*-assoc _ _ _) (*-congˡ (product-union S T x))
product-union (true ∷ S) (true ∷ T) (b ∷ x) = trans (swap-middle _ _ _ _) (*-cong (idempotent b) (product-union S T x))

-- Σ_S λ_S X_S(x).
L : ∀ {k} → (Bits k → Carrier) → Bits k → Carrier
L λ′ x = Σ (λ S → λ′ S * X S x)

square-expand : ∀ {k} (λ′ : Bits k → Carrier) x →
  L λ′ x * L λ′ x ≈ Σ (λ S → Σ (λ T → λ′ S * λ′ T * X (S ∪ T) x))
square-expand {k} λ′ x = begin
  L λ′ x * L λ′ x                                        ≈⟨ trans (*-comm _ _) (sym (Σ-*ˡ {k} (L λ′ x) _)) ⟩
  Σ (λ S → L λ′ x * (λ′ S * X S x))                      ≈⟨ Σ-cong {k} (λ S → trans (*-comm _ _) (sym (Σ-*ˡ {k} (λ′ S * X S x) _))) ⟩
  Σ (λ S → Σ (λ T → λ′ S * X S x * (λ′ T * X T x)))       ≈⟨ Σ-cong {k} (λ S → Σ-cong {k} (λ T → trans (swap-middle _ _ _ _) (*-congˡ (product-union S T x)))) ⟩
  Σ (λ S → Σ (λ T → λ′ S * λ′ T * X (S ∪ T) x))          ∎

at-zero : ∀ {k} (λ′ : Bits k → Carrier) → L λ′ empty ≈ λ′ empty
at-zero {zero} λ′ = *-identityʳ _
at-zero {suc k} λ′ = trans (+-congˡ (trans (Σ-cong {k} (λ S → trans (*-congˡ (zeroˡ _)) (zeroʳ _))) (Σ-zero k)))
  (trans (+-identityʳ _) (at-zero (λ S → λ′ (false ∷ S))))
  where
  Σ-zero : ∀ k → Σ {k} (λ _ → 0#) ≈ 0#
  Σ-zero zero = refl
  Σ-zero (suc k) = trans (+-cong (Σ-zero k) (Σ-zero k)) (+-identityˡ 0#)

------------------------------------------------------------------------
-- Averages over samples

private
  sum-Σ : ∀ {n k} (f : Fin n → Bits k → Carrier) → sum (λ ω → Σ (λ S → f ω S)) ≈ Σ (λ S → sum (λ ω → f ω S))
  sum-Σ {n} {zero} f = refl
  sum-Σ {n} {suc k} f = trans (∑-distrib-+ {n} _ _) (+-cong (sum-Σ {n} {k} (λ ω S → f ω (false ∷ S))) (sum-Σ {n} {k} (λ ω S → f ω (true ∷ S))))

module _ {n k} (w : Fin n → Carrier) (x : Fin n → Bits k) where

  -- m(U) = E[X_U].
  moment : Bits k → Carrier
  moment U = sum (λ ω → w ω * X U (x ω))

  average-square : ∀ (λ′ : Bits k → Carrier) →
    sum (λ ω → w ω * (L λ′ (x ω) * L λ′ (x ω))) ≈ Σ (λ S → Σ (λ T → λ′ S * λ′ T * moment (S ∪ T)))
  average-square λ′ = begin
    sum (λ ω → w ω * (L λ′ (x ω) * L λ′ (x ω)))
      ≈⟨ sum-cong-≋ {n} (λ ω → trans (*-congˡ (square-expand λ′ (x ω)))
           (trans (sym (Σ-*ˡ {k} (w ω) _)) (Σ-cong {k} (λ S → sym (Σ-*ˡ {k} (w ω) _))))) ⟩
    sum (λ ω → Σ (λ S → Σ (λ T → w ω * (λ′ S * λ′ T * X (S ∪ T) (x ω)))))
      ≈⟨ trans (sum-Σ {n} {k} _) (Σ-cong {k} (λ S → sum-Σ {n} {k} _)) ⟩
    Σ (λ S → Σ (λ T → sum (λ ω → w ω * (λ′ S * λ′ T * X (S ∪ T) (x ω)))))
      ≈⟨ Σ-cong {k} (λ S → Σ-cong {k} (λ T → trans (sum-cong-≋ {n} (λ ω → solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) refl (w ω) (λ′ S * λ′ T) _))
           (sym (*-distribˡ-sum {n} (λ′ S * λ′ T) (λ ω → w ω * X (S ∪ T) (x ω)))))) ⟩
    Σ (λ S → Σ (λ T → λ′ S * λ′ T * moment (S ∪ T))) ∎

------------------------------------------------------------------------
-- The majorant

module Majorant {ℓ′} (O : Probability.Order.Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : ∀ x → Probability.Order.Ordered._≤_ O 0# (x * x)) where

  open Probability.Order.Ordered O
  open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
  open Properties O using (sum-mono)

  -- "No event occurs".
  none : ∀ {k} → Bits k → Bool
  none [] = true
  none (true ∷ x) = false
  none (false ∷ x) = none x

  private
    none-true : ∀ {k} (x : Bits k) → none x ≡ true → x ≡ empty
    none-true [] _ = P.refl
    none-true (false ∷ x) e = P.cong (false ∷_) (none-true x e)

  -- [no event] ≤ (Σ_S λ_S X_S)² when λ_∅ = 1.
  majorant : ∀ {k} (λ′ : Bits k → Carrier) → λ′ empty ≈ 1# → ∀ x → indicator (none x) ≤ L λ′ x * L λ′ x
  majorant λ′ e x with none x in eq
  ... | false = square-nonneg _
  ... | true = P.subst (λ y → 1# ≤ L λ′ y * L λ′ y) (P.sym (none-true x eq))
      (≤-reflexive (sym (trans (*-cong (trans (at-zero λ′) e) (trans (at-zero λ′) e)) (*-identityˡ 1#))))

  -- Pr[no event] ≤ Σ_{S,T} λ_S λ_T m(S ∪ T).
  sieve-bound : ∀ {n k} (w : Fin n → Carrier) (x : Fin n → Bits k) (λ′ : Bits k → Carrier) →
    (∀ ω → 0# ≤ w ω) → λ′ empty ≈ 1# →
    sum (λ ω → w ω * indicator (none (x ω))) ≤ Σ (λ S → Σ (λ T → λ′ S * λ′ T * moment w x (S ∪ T)))
  sieve-bound w x λ′ w≥0 e = ≤-trans (sum-mono (λ ω → *-mono-nonneg (w≥0 ω) (majorant λ′ e (x ω))))
    (≤-reflexive (average-square w x λ′))
