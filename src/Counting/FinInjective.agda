{-# OPTIONS --safe --without-K #-}
-- An injective map Fin n → Fin n is a bijection, constructively.
--
-- For a target y, search all x for f x = y (`any?`). If none exists,
-- f x ≠ y for every x, so punching y out of the codomain gives an
-- injective map Fin n → Fin (n − 1), which the pigeonhole principle
-- (stdlib `<⇒notInjective`) rules out. The preimage found by the search
-- gives the inverse (`preimage`, `bijection`).
module Counting.FinInjective where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (n<1+n)
open import Data.Fin.Base using (Fin; punchOut)
open import Data.Fin.Properties using (any?; _≟_; punchOut-injective; <⇒notInjective)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Function.Definitions using (Injective)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality
open import Data.Empty using (⊥; ⊥-elim)

private
  -- No injective map Fin n → Fin n misses a point.
  impossible : ∀ {n} (f : Fin n → Fin n) → Injective _≡_ _≡_ f → ∀ y → (∀ x → f x ≢ y) → ⊥
  impossible {suc n} f inj y miss = <⇒notInjective {f = g} (n<1+n n) g-injective
    where
    g : Fin (suc n) → Fin n
    g x = punchOut {i = y} {j = f x} (λ e → miss x (sym e))
    g-injective : Injective _≡_ _≡_ g
    g-injective {x} {x′} e = inj (punchOut-injective (λ e → miss x (sym e)) (λ e → miss x′ (sym e)) e)

module _ {n} (f : Fin n → Fin n) (injective : Injective _≡_ _≡_ f) where

  preimage : ∀ y → ∃ λ x → f x ≡ y
  preimage y with any? (λ x → f x ≟ y)
  ... | yes found = found
  ... | no none = ⊥-elim (impossible f injective y (λ x e → none (x , e)))

  bijection : Fin n ↔ Fin n
  bijection = mk↔ₛ′ f (λ y → proj₁ (preimage y)) (λ y → proj₂ (preimage y)) (λ x → injective (proj₂ (preimage (f x))))
