{-# OPTIONS --safe --without-K #-}
-- Four equally likely outcomes with hit counts T = 0, 1, 1, 2. The event
-- B = {T ≥ 2} satisfies [B] ≤ C(T, 2), checked on the feature domain
-- {0, 1, 2}. From the moment interval E C(T, 2) ∈ [0, 1/4]:
-- P(B) ≤ 1/4.
module Certificate.MomentMajorantExample where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _≤_; _*_)
import Data.Rational.Base
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.RationalOrder using (ordered)
open import Certificate.MomentMajorant QP.+-*-commutativeRing ordered QP._≤?_ QP.≤-total

w : Fin 4 → ℚ
w _ = + 1 / 4

T : Fin 4 → Fin 3
T zero = zero
T (suc zero) = suc zero
T (suc (suc zero)) = suc zero
T (suc (suc (suc zero))) = suc (suc zero)

B : Fin 4 → Bool
B (suc (suc (suc zero))) = true
B _ = false

-- One basis function: φ(t) = C(t, 2).
φ : Fin 1 → Fin 3 → ℚ
φ _ (suc (suc zero)) = 1ℚ
φ _ _ = 0ℚ

a : Fin 1 → ℚ
a _ = 1ℚ

b : Fin 3 → Bool
b (suc (suc zero)) = true
b _ = false

majorant : Majorant w (λ _ → from-yes (0ℚ QP.≤? + 1 / 4)) T B φ a 1ℚ
majorant = domain-sound w (λ _ → from-yes (0ℚ QP.≤? + 1 / 4)) T B φ a 1ℚ b
  (λ { (suc (suc (suc zero))) _ → refl ; zero () ; (suc zero) () ; (suc (suc zero)) () })
  (from-yes (0ℚ QP.≤? 1ℚ)) refl

quarter : ℚ
quarter = + 1 / 4

-- d·P(B) ≤ Σ high = 1/4, with both sides computed.
bound : 1ℚ * (quarter * 0ℚ Data.Rational.Base.+ (quarter * 0ℚ Data.Rational.Base.+ (quarter * 0ℚ Data.Rational.Base.+ (quarter * 1ℚ Data.Rational.Base.+ 0ℚ)))) ≤ 1ℚ * quarter Data.Rational.Base.+ 0ℚ
bound = event-bound w (λ _ → from-yes (0ℚ QP.≤? + 1 / 4)) T B φ a 1ℚ majorant (λ _ → 0ℚ) (λ _ → + 1 / 4)
  (λ _ → from-yes (0ℚ QP.≤? 1ℚ * moment w (λ _ → from-yes (0ℚ QP.≤? + 1 / 4)) T B φ a 1ℚ zero) ,
         from-yes (1ℚ * moment w (λ _ → from-yes (0ℚ QP.≤? + 1 / 4)) T B φ a 1ℚ zero QP.≤? + 1 / 4))
