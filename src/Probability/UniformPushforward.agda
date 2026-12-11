{-# OPTIONS --safe --without-K #-}
-- Pushforward of the uniform law has fibre-counting weights.
--
-- For f : Fin (suc n) → Fin m and the uniform law U on Fin (suc n),
--   (f₊U)(j) = |f⁻¹(j)| / (n + 1)                          (`weight`).
-- Hence if every fibre has the same size k, f₊U is constant k/(n + 1)
-- (`constant-fibres`): it is the uniform law on Fin m when k·m = n + 1.
-- This is the counting form of "uniform pushforward through a regular
-- map" (e.g. surjective linear maps, `LinearAlgebra.AffineView`).
-- Composition of pushforwards needs no new proof: it is
-- `Probability.Weights.bind-assoc` with deterministic kernels.
module Probability.UniformPushforward where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality
open import Data.Rational.Base as ℚ using (ℚ)
open import Probability.Rational

module _ {n m : ℕ} (f : Fin (suc n) → Fin m) where

  fibre : Fin m → Fin (suc n) → _
  fibre j i = does (f i ≟ j)

  weight : ∀ j → weights (pushforward f (uniform n)) j ≡ weights (uniform n) Data.Fin.Base.zero ℚ.* ofℕ (count (fibre j))
  weight j = trans (E-cong {suc n} {weights (uniform n)} {weights (uniform n)} (λ _ → refl) (λ i → I-decide (f i) j)) (uniform-Pr n (fibre j))
    where import Data.Fin.Base

  constant-fibres : ∀ k → (∀ j → count (fibre j) ≡ k) →
    ∀ j → weights (pushforward f (uniform n)) j ≡ weights (uniform n) Data.Fin.Base.zero ℚ.* ofℕ k
  constant-fibres k same j = trans (weight j) (cong (λ c → weights (uniform n) Data.Fin.Base.zero ℚ.* ofℕ c) (same j))
    where import Data.Fin.Base
