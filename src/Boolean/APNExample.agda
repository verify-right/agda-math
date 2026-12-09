{-# OPTIONS --safe --without-K #-}
-- Instances of `Boolean.APN` over 𝔽₂ = (Bool, xor, ∧).
module Boolean.APNExample where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Algebra.Construct.DirectProduct using (abelianGroup)
open import Boolean.APN

-- The cube map on 𝔽₂ is APN.
no-zero-divisors : ∀ x y → (x Data.Bool.Base.∧ y) ≡ false → x ≡ false ⊎ y ≡ false
no-zero-divisors false y _ = inj₁ refl
no-zero-divisors true y e = inj₂ e

open Cube xor-∧-commutativeRing refl no-zero-divisors using (cube-APN) public

-- The identity of 𝔽₂² is not APN: D_a id is constant, here with three
-- distinct solutions 00, 10, 01 for a = 10.
𝔽₂ : AbelianGroup _ _
𝔽₂ = CommutativeRing.+-abelianGroup xor-∧-commutativeRing

𝔽₂² : AbelianGroup _ _
𝔽₂² = abelianGroup 𝔽₂ 𝔽₂

self : ∀ x → AbelianGroup._≈_ 𝔽₂² (AbelianGroup._∙_ 𝔽₂² x x) (AbelianGroup.ε 𝔽₂²)
self (false , false) = refl , refl
self (false , true) = refl , refl
self (true , false) = refl , refl
self (true , true) = refl , refl

open APN 𝔽₂² 𝔽₂² self self (λ x → x) (λ e → e) renaming (APN to IsAPN)

identity-not-APN : ¬ IsAPN
identity-not-APN apn with apn (true , false) (λ ()) (false , false) (true , false) (false , true) (refl , refl) (refl , refl)
... | inj₁ (() , _)
... | inj₂ (inj₁ (_ , ()))
... | inj₂ (inj₂ (() , _))
