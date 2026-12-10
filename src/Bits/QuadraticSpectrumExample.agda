{-# OPTIONS --safe --without-K #-}
-- Over ℤ with n = 2. The inner product q(x) = x₀x₁ has polarization
-- vector v_h = (h₁, h₀), so K = 0 and W_f(a)² = 4 for every a (bent). The
-- linear function q(x) = x₀ has v_h = 0, so K = 𝔽₂² and W_f(a)² is 16 at
-- a = (1, 0) and 0 elsewhere.
module Bits.QuadraticSpectrumExample where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.Walsh +-*-commutativeRing using (Bits; W)
open import Bits.QuadraticSpectrum +-*-commutativeRing
open import Data.Integer.Base using (_*_)

ip : Bits 2 → Bool
ip (a ∷ b ∷ []) = a ∧ b

ip-polar : Bits 2 → Bits 2
ip-polar (a ∷ b ∷ []) = b ∷ a ∷ []

ip-quadratic : Quadratic ip ip-polar
ip-quadratic (false ∷ false ∷ []) (false ∷ false ∷ []) = refl
ip-quadratic (false ∷ false ∷ []) (false ∷ true ∷ []) = refl
ip-quadratic (false ∷ false ∷ []) (true ∷ false ∷ []) = refl
ip-quadratic (false ∷ false ∷ []) (true ∷ true ∷ []) = refl
ip-quadratic (false ∷ true ∷ []) (false ∷ false ∷ []) = refl
ip-quadratic (false ∷ true ∷ []) (false ∷ true ∷ []) = refl
ip-quadratic (false ∷ true ∷ []) (true ∷ false ∷ []) = refl
ip-quadratic (false ∷ true ∷ []) (true ∷ true ∷ []) = refl
ip-quadratic (true ∷ false ∷ []) (false ∷ false ∷ []) = refl
ip-quadratic (true ∷ false ∷ []) (false ∷ true ∷ []) = refl
ip-quadratic (true ∷ false ∷ []) (true ∷ false ∷ []) = refl
ip-quadratic (true ∷ false ∷ []) (true ∷ true ∷ []) = refl
ip-quadratic (true ∷ true ∷ []) (false ∷ false ∷ []) = refl
ip-quadratic (true ∷ true ∷ []) (false ∷ true ∷ []) = refl
ip-quadratic (true ∷ true ∷ []) (true ∷ false ∷ []) = refl
ip-quadratic (true ∷ true ∷ []) (true ∷ true ∷ []) = refl

bent : ∀ a → W (f ip ip-polar ip-quadratic) a * W (f ip ip-polar ip-quadratic) a ≡ + 4
bent (false ∷ false ∷ []) = refl
bent (false ∷ true ∷ []) = refl
bent (true ∷ false ∷ []) = refl
bent (true ∷ true ∷ []) = refl

first : Bits 2 → Bool
first (a ∷ _ ∷ []) = a

first-quadratic : Quadratic first (λ _ → zeros)
first-quadratic (false ∷ _ ∷ []) (false ∷ _ ∷ []) = refl
first-quadratic (false ∷ _ ∷ []) (true ∷ _ ∷ []) = refl
first-quadratic (true ∷ _ ∷ []) (false ∷ _ ∷ []) = refl
first-quadratic (true ∷ _ ∷ []) (true ∷ _ ∷ []) = refl

peak : W (f first (λ _ → zeros) first-quadratic) (true ∷ false ∷ []) * W (f first (λ _ → zeros) first-quadratic) (true ∷ false ∷ []) ≡ + 16
peak = spectrum-square first (λ _ → zeros) first-quadratic (true ∷ false ∷ [])
