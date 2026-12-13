{-# OPTIONS --safe --without-K #-}
-- Individual-degree bounds for sparse term lists.
-- A bound is d : Fin k → ℕ; `Within d p` says every exponent vector of the
-- term list p has i-th entry at most d i.
module Certificate.Degree where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup)
open import Data.List.Base using (List; _++_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (_×_; proj₂)

Deg : ℕ → Set
Deg k = Fin k → ℕ

_≼_ : ∀ {k} → Vec ℕ k → Deg k → Set
γ ≼ d = ∀ i → lookup γ i ≤ d i

Within : ∀ {A : Set} {k} → Deg k → List (A × Vec ℕ k) → Set
Within d = All (λ t → proj₂ t ≼ d)

within-++ : ∀ {A : Set} {k} {d : Deg k} {p r : List (A × Vec ℕ k)} → Within d p → Within d r → Within d (p ++ r)
within-++ = ++⁺
