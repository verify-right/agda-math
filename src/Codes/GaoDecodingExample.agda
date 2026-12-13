{-# OPTIONS --safe --without-K #-}
-- Gao decoding over 𝔽₇ at the points 0, …, 5 with k₀ = 2 and e = 2
-- (n = 6 ≥ k₀ + 2e). The message is f = 3 + 2X, sent as
-- (3, 5, 0, 2, 4, 6); the received word y = (3, 6, 0, 2, 6, 6) has errors
-- at the points 1 and 4. a = 3 + X + X² + X³ + 5X⁴ + 2X⁵ interpolates y.
-- `gao` returns f, found by the Euclidean run on (Π(X − xᵢ), a), and the
-- computation is checked by `refl`.
module Codes.GaoDecodingExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing; _*_; 1#)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl
inverse 2F _ = 4F , refl
inverse 3F _ = 5F , refl
inverse 4F _ = 2F , refl
inverse 5F _ = 3F , refl
inverse 6F _ = 6F , refl

open import Algebra.Polynomial.Base isCommutativeRing using (Poly; coeff)
open import Codes.GaoDecoding isCommutativeRing _≟_ inverse (λ ())

xs : List (Fin 7)
xs = 0F ∷ 1F ∷ 2F ∷ 3F ∷ 4F ∷ 5F ∷ []

-- The received word.
y : Fin 7 → Fin 7
y 0F = 3F
y 1F = 6F
y 2F = 0F
y 3F = 2F
y 4F = 6F
y 5F = 6F
y 6F = 0F

a : Poly
a = 3F ∷ 1F ∷ 1F ∷ 1F ∷ 5F ∷ 2F ∷ []

le : 2 ℕ.+ 2 ℕ.+ 2 ≤ 6
le = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

open GaoRun y xs a 2 2 le

-- The coefficients of the decoded message.
coefficient : ℕ → Maybe Poly → Maybe (Fin 7)
coefficient n nothing = nothing
coefficient n (just p) = just (coeff p n)

decoded-0 : coefficient 0 gao ≡ just 3F
decoded-0 = refl

decoded-1 : coefficient 1 gao ≡ just 2F
decoded-1 = refl

decoded-2 : coefficient 2 gao ≡ just 0F
decoded-2 = refl
