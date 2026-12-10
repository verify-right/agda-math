{-# OPTIONS --safe --without-K #-}
-- The number-theoretic transform of length 4 over 𝔽₅: V = U = ℤ/4 and
-- e(v, u) = 2^(vu) (2 has order 4 mod 5). Both hypotheses are checked
-- exhaustively, so applying the transform twice returns 4·f(−y)
-- (`twice`).
module Fourier.PairingInversionExample where

open import Data.Nat.Base as ℕ using (ℕ; _%_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Nat.DivMod using (m%n<n)
open import Relation.Nullary.Decidable using (from-yes; _→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₅ : CommutativeRing _ _
𝔽₅ = ring (modular 4) (from-yes (laws? (modular 4)))

open CommutativeRing 𝔽₅ using (_*_; _+_; 0#; 1#)

_⊕_ : Fin 4 → Fin 4 → Fin 4
v ⊕ y = fromℕ< (m%n<n (toℕ v ℕ.+ toℕ y) 4)

⊖_ : Fin 4 → Fin 4
⊖ y = fromℕ< (m%n<n (4 ℕ.∸ toℕ y) 4)

power-of-two : ℕ → Fin 5
power-of-two 0 = 1F
power-of-two 1 = 2F
power-of-two 2 = 4F
power-of-two _ = 3F

e : Fin 4 → Fin 4 → Fin 5
e v u = power-of-two ((toℕ v ℕ.* toℕ u) % 4)

cancel : ∀ v y → v ⊕ y ≡ 0F → v ≡ ⊖ y
cancel = from-yes (all? λ v → all? λ y → (v ⊕ y ≟ 0F) →? (v ≟ ⊖ y))

inverse : ∀ y → (⊖ y) ⊕ y ≡ 0F
inverse = from-yes (all? λ y → (⊖ y) ⊕ y ≟ 0F)

character : ∀ v y u → e (v ⊕ y) u ≡ e v u * e y u
character = from-yes (all? λ v → all? λ y → all? λ u → e (v ⊕ y) u ≟ e v u * e y u)

open import Fourier.PairingInversion 𝔽₅ _⊕_ ⊖_ 0F cancel inverse e character
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring 𝔽₅) using (sum)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring 𝔽₅) using (_×_)
open import Relation.Nullary using (does)

orthogonal : ∀ w → sum {4} (e w) ≡ ind (does (w ≟ 0F)) * (4 × 1#)
orthogonal = from-yes (all? λ w → sum {4} (e w) ≟ ind (does (w ≟ 0F)) * (4 × 1#))

twice : ∀ f y → G orthogonal (F orthogonal f) y ≡ f (⊖ y) * (4 × 1#)
twice = inversion orthogonal
