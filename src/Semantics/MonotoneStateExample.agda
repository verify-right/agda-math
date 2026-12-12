{-# OPTIONS --safe --without-K #-}

-- An append-only log of naturals ordered by length: "the log has at
-- least 2 entries" is stable, so it holds after any further appends.
module Semantics.MonotoneStateExample where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Semantics.Simulation using (LTS; Run; done; _∷_)

Log : LTS ℕ _
Log = record { State = List ℕ ; Init = λ l → l ≡ [] ; Step = λ l x l′ → l′ ≡ x ∷ l }

open import Semantics.MonotoneState using (witnessed)

long : List ℕ → Set
long l = 2 ≤ length l

stays-long : Run Log (1 ∷ 2 ∷ []) (3 ∷ 4 ∷ []) (4 ∷ 3 ∷ 1 ∷ 2 ∷ []) → long (4 ∷ 3 ∷ 1 ∷ 2 ∷ [])
stays-long = witnessed Log (λ l l′ → length l ≤ length l′) ≤-refl ≤-trans
  (λ { refl → n≤1+n _ }) {P = long} (λ {x} {y} → long-stable {x} {y}) (s≤s (s≤s z≤n))
  where
  long-stable : ∀ {x y : List ℕ} → length x ≤ length y → long x → long y
  long-stable le p = ≤-trans p le
