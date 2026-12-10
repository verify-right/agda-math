{-# OPTIONS --safe --without-K #-}
-- Reachability as a least fixed point: with edges 0 → 1 → 2 on Fin 4 and
-- start {0}, F S = {0} ∪ post(S) is monotone; its least fixed point is
-- {0, 1, 2} (`value`), reached after three steps.
module Order.LeastFixedPointExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _⊆_; _∪_; inside; outside; ⁅_⁆)
open import Data.Fin.Subset.Properties using (p⊆p∪q; q⊆p∪q; x∈p∪q⁻)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Vec.Base using (_∷_; []; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- post(S): one step along 0 → 1 → 2.
post : Subset 4 → Subset 4
post (a ∷ b ∷ c ∷ d ∷ []) = outside ∷ a ∷ b ∷ outside ∷ []

post-mono : ∀ {p q} → p ⊆ q → post p ⊆ post q
post-mono {a ∷ b ∷ c ∷ d ∷ []} {a′ ∷ b′ ∷ c′ ∷ d′ ∷ []} h (there here) with h here
... | here = there here
post-mono {a ∷ b ∷ c ∷ d ∷ []} {a′ ∷ b′ ∷ c′ ∷ d′ ∷ []} h (there (there here)) with h (there here)
... | there here = there (there here)
post-mono {a ∷ b ∷ c ∷ d ∷ []} {a′ ∷ b′ ∷ c′ ∷ d′ ∷ []} h (there (there (there (there ()))))

F : Subset 4 → Subset 4
F S = ⁅ 0F ⁆ ∪ post S

F-mono : ∀ {p q} → p ⊆ q → F p ⊆ F q
F-mono {p} {q} h x∈ with x∈p∪q⁻ ⁅ 0F ⁆ (post p) x∈
... | inj₁ x∈0 = p⊆p∪q (post q) x∈0
... | inj₂ x∈post = q⊆p∪q ⁅ 0F ⁆ (post q) (post-mono h x∈post)

open import Order.LeastFixedPoint F F-mono

value : lfp ≡ inside ∷ inside ∷ inside ∷ outside ∷ []
value = refl
