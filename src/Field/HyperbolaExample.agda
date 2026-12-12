{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₅: xy = 2 has 4 = q − 1 solutions and xy = 0 has 9 = 2q − 1.
module Field.HyperbolaExample where

open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₅ : CommutativeRing _ _
𝔽₅ = ring (modular 4) (from-yes (laws? (modular 4)))
open CommutativeRing 𝔽₅ using (_*_; 1#; *-assoc; *-identityˡ; zeroˡ)

inverse : ∀ x → x ≢ 0F → ∃ λ u → u * x ≡ 1# × x * u ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl , refl
inverse 2F _ = 3F , refl , refl
inverse 3F _ = 2F , refl , refl
inverse 4F _ = 4F , refl , refl

open import Field.Hyperbola _*_ 1# *-assoc *-identityˡ zeroˡ inverse

counts : _≡_ {A = ℕ × ℕ} (Σ (λ x → Σ (λ y → [ does ((x * y) ≟ 2F) ])) , Σ (λ x → Σ (λ y → [ does ((x * y) ≟ 0F) ]))) (4 , 9)
counts = refl

-- The theorem at r = 2: 4 + 1 = 5 + 5·0.
at-two = hyperbola 2F
