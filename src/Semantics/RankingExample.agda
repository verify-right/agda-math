{-# OPTIONS --safe --without-K #-}

-- Binary-digit stripping n ↦ ⌊n/2⌋ (halting at 0) decreases n, so it
-- halts; from 37 it halts at 0 after 6 steps (37 has 6 binary digits).
module Semantics.RankingExample where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _/_; _<_)
open import Data.Nat.DivMod using (m/n<m)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Semantics.Ranking

step : ℕ → Maybe ℕ
step zero    = nothing
step (suc n) = just (suc n / 2)

decrease : ∀ {x y} → step x ≡ just y → y < x
decrease {suc n} refl = m/n<m (suc n) 2 (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s Data.Nat.Base.z≤n))
  where import Data.Nat.Base

halted-at : proj₁ (halt step (λ n → n) decrease 37) ≡ 0
halted-at = refl

steps : proj₁ (proj₂ (halt step (λ n → n) decrease 37)) ≡ 6
steps = refl
