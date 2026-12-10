{-# OPTIONS --safe --without-K #-}
-- In 𝔽₇, x^7 = x holds for x = 5, and `fixed⇒prime` recovers x = 5·1.
module Algebra.PrimeFieldExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n; _<_)
open import Data.Nat.Primality using (prime?)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 5F)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (proj₁)
open import Relation.Nullary using (¬?)
open import Relation.Nullary.Decidable using (from-yes; _→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing; _*_; 1#)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring 𝔽₇) using (_×_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring 𝔽₇) using (_^_)

integral : ∀ {a b : Fin 7} → a ≢ 0F → b ≢ 0F → a * b ≢ 0F
integral {a} {b} = from-yes (all? λ a → all? λ b → ¬? (a ≟ 0F) →? ¬? (b ≟ 0F) →? ¬? (a * b ≟ 0F)) a b

distinct : ∀ m n → m < 7 → n < 7 → m × 1# ≡ n × 1# → m ≡ n
distinct 0 0 _ _ _ = refl
distinct 0 1 _ _ ()
distinct 0 2 _ _ ()
distinct 0 3 _ _ ()
distinct 0 4 _ _ ()
distinct 0 5 _ _ ()
distinct 0 6 _ _ ()
distinct 1 0 _ _ ()
distinct 1 1 _ _ _ = refl
distinct 1 2 _ _ ()
distinct 1 3 _ _ ()
distinct 1 4 _ _ ()
distinct 1 5 _ _ ()
distinct 1 6 _ _ ()
distinct 2 0 _ _ ()
distinct 2 1 _ _ ()
distinct 2 2 _ _ _ = refl
distinct 2 3 _ _ ()
distinct 2 4 _ _ ()
distinct 2 5 _ _ ()
distinct 2 6 _ _ ()
distinct 3 0 _ _ ()
distinct 3 1 _ _ ()
distinct 3 2 _ _ ()
distinct 3 3 _ _ _ = refl
distinct 3 4 _ _ ()
distinct 3 5 _ _ ()
distinct 3 6 _ _ ()
distinct 4 0 _ _ ()
distinct 4 1 _ _ ()
distinct 4 2 _ _ ()
distinct 4 3 _ _ ()
distinct 4 4 _ _ _ = refl
distinct 4 5 _ _ ()
distinct 4 6 _ _ ()
distinct 5 0 _ _ ()
distinct 5 1 _ _ ()
distinct 5 2 _ _ ()
distinct 5 3 _ _ ()
distinct 5 4 _ _ ()
distinct 5 5 _ _ _ = refl
distinct 5 6 _ _ ()
distinct 6 0 _ _ ()
distinct 6 1 _ _ ()
distinct 6 2 _ _ ()
distinct 6 3 _ _ ()
distinct 6 4 _ _ ()
distinct 6 5 _ _ ()
distinct 6 6 _ _ _ = refl
distinct (suc (suc (suc (suc (suc (suc (suc m))))))) n (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s ()))))))) _ _
distinct m (suc (suc (suc (suc (suc (suc (suc n))))))) _ (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s ()))))))) _

open import Algebra.PrimeField isCommutativeRing _≟_ (λ ()) integral (from-yes (prime? 7))

five : proj₁ (fixed⇒prime refl distinct 5F refl) ≡ 5
five = refl
