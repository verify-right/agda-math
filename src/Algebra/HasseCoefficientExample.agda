{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃: D⁽¹⁾(X³) = 3X² = 0 and D⁽²⁾(X³) = 3X = 0; D⁽³⁾(X³) = 1.
module Algebra.HasseCoefficientExample where

open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))
open CommutativeRing 𝔽₃ using (commutativeSemiring)
open import Polynomial.Hasse commutativeSemiring using (hasse)
open import Algebra.HasseCoefficient commutativeSemiring

first : hasse 1 (monomial 3) ≡ 0F ∷ 0F ∷ 0F ∷ 0F ∷ []
first = refl

third : hasse 3 (monomial 3) ≡ 1F ∷ 0F ∷ 0F ∷ 0F ∷ []
third = refl

-- The theorem, with p ∣ C(3, k) for k = 1, 2 given explicitly.
vanishes = Characteristic.hasse-power {3} refl divides
  where
  open import Data.Nat.Base using (ℕ; _<_; s≤s; z≤n)
  open import Data.Product.Base using (Σ)
  open import Data.Nat.Combinatorics using (_C_)
  divides : ∀ k → 0 < k → k < 3 → Σ ℕ λ t → 3 C k ≡ t Data.Nat.Base.* 3
  divides 1 _ _ = 1 , refl
  divides 2 _ _ = 1 , refl
  divides 0 () _
  divides (Data.Nat.Base.suc (Data.Nat.Base.suc (Data.Nat.Base.suc _))) _ (s≤s (s≤s (s≤s ())))
