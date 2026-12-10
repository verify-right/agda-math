{-# OPTIONS --safe --without-K #-}
-- Symbols are natural numbers. A record (tag, payload list) with tags 0
-- and 1 encodes (inj₁ 5, [7, 8]) as 0 5 2 7 8 (`encoded`), and decoding
-- returns the value and the unread rest (`decoded`).
module Encoding.CodecExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Encoding.Codec ℕ

tag? : ∀ x → (x ≡ 0) ⊎ (x ≡ 1) ⊎ (((x ≡ 0) → ⊥) × ((x ≡ 1) → ⊥))
tag? 0 = inj₁ refl
tag? 1 = inj₂ (inj₁ refl)
tag? (suc (suc x)) = inj₂ (inj₂ ((λ ()) , (λ ())))

open Tagged 0 1 tag? (λ ())
open Lists symbol

record-codec : Codec ((ℕ ⊎ ℕ) × List ℕ)
record-codec = (symbol ⊕ symbol) ⊗ list symbol

encoded : encode record-codec (inj₁ 5 , 7 ∷ 8 ∷ []) ≡ 0 ∷ 5 ∷ 2 ∷ 7 ∷ 8 ∷ []
encoded = refl

decoded : decode record-codec (0 ∷ 5 ∷ 2 ∷ 7 ∷ 8 ∷ 9 ∷ []) ≡ just ((inj₁ 5 , 7 ∷ 8 ∷ []) , 9 ∷ [])
decoded = refl
