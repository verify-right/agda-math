{-# OPTIONS --safe --without-K #-}

-- Parity analysis.  The reachable set of n ↦ n + 2 from 0 is the least
-- S with F S ⊆ S, where F S = {0} ∪ {n + 2 | n ∈ S}.  The abstract state
-- "even" (γ even = even numbers) satisfies F♯ even = even, so the
-- evens are an inductive invariant: F(evens) ⊆ evens.
module Order.GaloisConnectionExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (0ℓ)
open import Relation.Binary.Bundles using (Preorder)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; isEquivalence)
open import Relation.Unary using (Pred; _⊆_)
open import Order.GaloisConnection using (module Concretisation)

-- Predicates on ℕ ordered by inclusion.
Sets : Preorder _ _ _
Sets = record
  { Carrier = Pred ℕ 0ℓ
  ; _≈_ = λ P Q → P ⊆ Q × Q ⊆ P
  ; _≲_ = _⊆_
  ; isPreorder = record
    { isEquivalence = record
      { refl = (λ x → x) , (λ x → x)
      ; sym = λ (p , q) → q , p
      ; trans = λ (p , q) (p′ , q′) → (λ x → p′ (p x)) , (λ x → q (q′ x)) }
    ; reflexive = λ (p , _) → p
    ; trans = λ p q x → q (p x) } }

-- Abstract parities: ⊥ ≤ even, odd ≤ ⊤.
data Parity : Set where
  none even odd any : Parity

data _≤ₚ_ : Parity → Parity → Set where
  none≤ : ∀ {p} → none ≤ₚ p
  ≤any  : ∀ {p} → p ≤ₚ any
  even≤ : even ≤ₚ even
  odd≤  : odd ≤ₚ odd

≤ₚ-trans : ∀ {p q r} → p ≤ₚ q → q ≤ₚ r → p ≤ₚ r
≤ₚ-trans none≤ _ = none≤
≤ₚ-trans ≤any ≤any = ≤any
≤ₚ-trans even≤ q = q
≤ₚ-trans odd≤ q = q

≤ₚ-refl : ∀ {p} → p ≤ₚ p
≤ₚ-refl {none} = none≤
≤ₚ-refl {even} = even≤
≤ₚ-refl {odd} = odd≤
≤ₚ-refl {any} = ≤any

Parities : Preorder _ _ _
Parities = record
  { Carrier = Parity ; _≈_ = _≡_ ; _≲_ = _≤ₚ_
  ; isPreorder = record
    { isEquivalence = isEquivalence
    ; reflexive = λ { refl → ≤ₚ-refl }
    ; trans = ≤ₚ-trans } }

Even Odd : ℕ → Set
Even zero = ⊤
Even (suc n) = Odd n
Odd zero = ⊥
Odd (suc n) = Even n

γ : Parity → Pred ℕ 0ℓ
γ none _ = ⊥
γ even n = Even n
γ odd n = Odd n
γ any _ = ⊤

γ-mono : ∀ {p q} → p ≤ₚ q → γ p ⊆ γ q
γ-mono none≤ ()
γ-mono ≤any _ = tt
γ-mono even≤ x = x
γ-mono odd≤ x = x

-- Concrete step and its abstraction.
F : Pred ℕ 0ℓ → Pred ℕ 0ℓ
F S n = n ≡ 0 ⊎ Σ′ n
  where
  Σ′ : ℕ → Set
  Σ′ (suc (suc m)) = S m
  Σ′ _ = ⊥

F♯ : Parity → Parity
F♯ even = even
F♯ _ = any

sound : ∀ a → F (γ a) ⊆ γ (F♯ a)
sound none _ = tt
sound odd _ = tt
sound any _ = tt
sound even {n} (inj₁ refl) = tt
sound even {suc (suc m)} (inj₂ e) = e

open Concretisation Sets Parities γ γ-mono
open Abstraction F F♯ sound

-- The even numbers are closed under the step.
evens-invariant : F Even ⊆ Even
evens-invariant = invariant even≤
