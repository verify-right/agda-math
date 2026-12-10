{-# OPTIONS --safe --without-K #-}
-- Two quadratic functions on 𝔽₂² over ℤ.
--
-- q(x) = x₀x₁ has polarization v_h = (h₁, h₀) and radical K = {0}; its
-- squared spectrum is 2²·|K| = 4 everywhere (q is bent).
-- p(x) = x₀ is linear: v = 0 and K = 𝔽₂². Then φ_a = ⟨a, ·⟩ + p vanishes on
-- K only for a = (1, 0), where W² = 2²·4 = 16; elsewhere W = 0.
module Bits.QuadraticDichotomyExample where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
import Data.Bool.Properties as B
open import Data.Vec.Base using ([]; _∷_)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; _*_)
import Data.Integer.Properties as ℤP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.Walsh ℤP.+-*-commutativeRing using (Bits; W; sign)
open import Bits.QuadraticSpectrum ℤP.+-*-commutativeRing using (Quadratic; zeros)
open import Bits.QuadraticDichotomy ℤP.+-*-commutativeRing
import Ring.IntegerSolver
module 𝔹 = Ring.IntegerSolver B.xor-∧-commutativeRing

q p : Bits 2 → Bool
q (x₀ ∷ x₁ ∷ []) = x₀ ∧ x₁
p (x₀ ∷ x₁ ∷ []) = x₀

vq vp : Bits 2 → Bits 2
vq (h₀ ∷ h₁ ∷ []) = h₁ ∷ h₀ ∷ []
vp _ = zeros

q-quadratic : Quadratic q vq
q-quadratic (a ∷ b ∷ []) (c ∷ d ∷ []) =
  𝔹.solve 4 (λ a b c d → (a 𝔹.:+ c) 𝔹.:* (b 𝔹.:+ d) 𝔹.:= (a 𝔹.:* b 𝔹.:+ c 𝔹.:* d) 𝔹.:+ (b 𝔹.:* c 𝔹.:+ (a 𝔹.:* d 𝔹.:+ 𝔹.con (+ 0)))) refl a b c d

p-quadratic : Quadratic p vp
p-quadratic (a ∷ b ∷ []) (c ∷ d ∷ []) = 𝔹.solve 2 (λ a c → a 𝔹.:+ c 𝔹.:= (a 𝔹.:+ c) 𝔹.:+ 𝔹.con (+ 0)) refl a c

fq fp : Bits 2 → ℤ
fq x = sign (q x)
fp x = sign (p x)

bent : W fq (true ∷ false ∷ []) * W fq (true ∷ false ∷ []) ≡ + 4
bent = refl

peak : W fp (true ∷ false ∷ []) * W fp (true ∷ false ∷ []) ≡ + 16
peak = refl

vanishes : W fp (false ∷ true ∷ []) ≡ 0ℤ
vanishes = refl

-- The radical of q is {0}, where φ_a vanishes, so W² = 4 for every a.
bent-everywhere : ∀ a → W fq a * W fq a ≡ + 4
bent-everywhere a = constant q vq q-quadratic a (vanish a)
  where
  vanish : ∀ a h → vq h ≡ zeros → φ q vq q-quadratic a h ≡ false
  vanish (a₀ ∷ a₁ ∷ []) (false ∷ false ∷ []) refl = cong₂ (λ x y → (x xor (y xor false)) xor false) (B.∧-zeroʳ a₀) (B.∧-zeroʳ a₁)
    where open import Relation.Binary.PropositionalEquality using (cong; cong₂)
