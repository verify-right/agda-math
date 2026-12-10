{-# OPTIONS --safe --without-K #-}
-- Bit vectors under XOR form an elementary abelian 2-group: associative,
-- commutative, with identity `zeros` and every element its own inverse.
-- XOR-sums over all of 𝔽₂ᵏ (`⨁`) are additive (`⨁-⊕`) and pick out a
-- single point against the equality indicator (`⨁-pick`).
module Bits.Xor where

open import Data.Bool.Base using (Bool; true; false; _xor_; _∧_; if_then_else_)
open import Data.Bool.Properties using (xor-comm; xor-assoc; xor-same)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Relation.Binary.PropositionalEquality

Bits : ℕ → Set
Bits = Vec Bool

_⊕_ : ∀ {n} → Bits n → Bits n → Bits n
_⊕_ = zipWith _xor_

zeros : ∀ {n} → Bits n
zeros {zero} = []
zeros {suc n} = false ∷ zeros

⊕-comm : ∀ {n} (x y : Bits n) → x ⊕ y ≡ y ⊕ x
⊕-comm [] [] = refl
⊕-comm (a ∷ x) (b ∷ y) = cong₂ _∷_ (xor-comm a b) (⊕-comm x y)

⊕-assoc : ∀ {n} (x y z : Bits n) → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
⊕-assoc [] [] [] = refl
⊕-assoc (a ∷ x) (b ∷ y) (c ∷ z) = cong₂ _∷_ (xor-assoc a b c) (⊕-assoc x y z)

⊕-identityˡ : ∀ {n} (x : Bits n) → zeros ⊕ x ≡ x
⊕-identityˡ [] = refl
⊕-identityˡ (a ∷ x) = cong (a ∷_) (⊕-identityˡ x)

⊕-identityʳ : ∀ {n} (x : Bits n) → x ⊕ zeros ≡ x
⊕-identityʳ x = trans (⊕-comm x zeros) (⊕-identityˡ x)

⊕-self : ∀ {n} (x : Bits n) → x ⊕ x ≡ zeros
⊕-self [] = refl
⊕-self (a ∷ x) = cong₂ _∷_ (xor-same a) (⊕-self x)

-- x ⊕ (x ⊕ y) = y.
⊕-cancelˡ : ∀ {n} (x y : Bits n) → x ⊕ (x ⊕ y) ≡ y
⊕-cancelˡ x y = trans (sym (⊕-assoc x x y)) (trans (cong (_⊕ y) (⊕-self x)) (⊕-identityˡ y))

------------------------------------------------------------------------
-- XOR-sums over 𝔽₂ᵏ

⨁ : ∀ {k m} → (Bits k → Bits m) → Bits m
⨁ {zero} f = f []
⨁ {suc k} f = ⨁ (λ x → f (false ∷ x)) ⊕ ⨁ (λ x → f (true ∷ x))

⨁-cong : ∀ {k m} {f g : Bits k → Bits m} → (∀ x → f x ≡ g x) → ⨁ f ≡ ⨁ g
⨁-cong {zero} e = e []
⨁-cong {suc k} e = cong₂ _⊕_ (⨁-cong (λ x → e (false ∷ x))) (⨁-cong (λ x → e (true ∷ x)))

⨁-zeros : ∀ {k m} → ⨁ {k} {m} (λ _ → zeros) ≡ zeros
⨁-zeros {zero} = refl
⨁-zeros {suc k} = trans (cong₂ _⊕_ (⨁-zeros {k}) (⨁-zeros {k})) (⊕-self zeros)

private
  swap-middle : ∀ {n} (a b c d : Bits n) → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  swap-middle a b c d = begin
    (a ⊕ b) ⊕ (c ⊕ d)   ≡⟨ ⊕-assoc a b (c ⊕ d) ⟩
    a ⊕ (b ⊕ (c ⊕ d))   ≡⟨ cong (a ⊕_) (sym (⊕-assoc b c d)) ⟩
    a ⊕ ((b ⊕ c) ⊕ d)   ≡⟨ cong (λ t → a ⊕ (t ⊕ d)) (⊕-comm b c) ⟩
    a ⊕ ((c ⊕ b) ⊕ d)   ≡⟨ cong (a ⊕_) (⊕-assoc c b d) ⟩
    a ⊕ (c ⊕ (b ⊕ d))   ≡⟨ sym (⊕-assoc a c (b ⊕ d)) ⟩
    (a ⊕ c) ⊕ (b ⊕ d)   ∎
    where open ≡-Reasoning

⨁-⊕ : ∀ {k m} (f g : Bits k → Bits m) → ⨁ (λ x → f x ⊕ g x) ≡ ⨁ f ⊕ ⨁ g
⨁-⊕ {zero} f g = refl
⨁-⊕ {suc k} f g = trans (cong₂ _⊕_ (⨁-⊕ {k} _ _) (⨁-⊕ {k} _ _)) (swap-middle _ _ _ _)

-- Equality test.
_==_ : ∀ {n} → Bits n → Bits n → Bool
[] == [] = true
(false ∷ x) == (false ∷ y) = x == y
(true ∷ x) == (true ∷ y) = x == y
(false ∷ x) == (true ∷ y) = false
(true ∷ x) == (false ∷ y) = false

-- Keep v where the test holds.
when : ∀ {m} → Bool → Bits m → Bits m
when b v = if b then v else zeros

⨁-pick : ∀ {k m} (J : Bits k) (g : Bits k → Bits m) → ⨁ (λ x → when (x == J) (g x)) ≡ g J
⨁-pick [] g = refl
⨁-pick {suc k} (false ∷ J) g = trans (cong₂ _⊕_ (⨁-pick J _) (⨁-zeros {k})) (⊕-identityʳ _)
⨁-pick {suc k} (true ∷ J) g = trans (cong₂ _⊕_ (⨁-zeros {k}) (⨁-pick J _)) (⊕-identityˡ _)
