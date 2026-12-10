{-# OPTIONS --safe --without-K #-}
-- ℤ/2 acting on {0, 1} by swapping, x = 0, κ = (1, 1/2): the only
-- stabilizer element is 0, so ‖v‖² = 2·κ(0) = 2 (`two`).
module Algebra.StabilizerSumExample where

open import Data.Rational.Base using (ℚ; ½; 1ℚ; 0ℚ; _+_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

_·_ : Fin 2 → Fin 2 → Fin 2
0F · b = b
1F · 0F = 1F
1F · 1F = 0F

shift : ∀ a (f : Fin 2 → ℚ) → f (a · 0F) + (f (a · 1F) + 0ℚ) ≡ f 0F + (f 1F + 0ℚ)
shift 0F f = refl
shift 1F f = swap (f 0F) (f 1F)
  where swap : ∀ x y → y + (x + 0ℚ) ≡ x + (y + 0ℚ)
        swap = solve-∀

act : Fin 2 → Fin 2 → Fin 2
act = _·_

compat : ∀ a s x → act (a · s) x ≡ act a (act s x)
compat 0F s x = refl
compat 1F 0F x = refl
compat 1F 1F 0F = refl
compat 1F 1F 1F = refl

injective : ∀ a {y z} → act a y ≡ act a z → y ≡ z
injective 0F e = e
injective 1F {0F} {0F} _ = refl
injective 1F {0F} {1F} ()
injective 1F {1F} {0F} ()
injective 1F {1F} {1F} _ = refl

open import Algebra.StabilizerSum QP.+-*-commutativeRing _·_ shift _≟_ act compat injective

κ : Fin 2 → ℚ
κ 0F = 1ℚ
κ 1F = ½

K : Fin 2 → Fin 2 → ℚ
K a b = κ (inv a · b)
  where inv : Fin 2 → Fin 2
        inv x = x

invariant : ∀ a s → K a (a · s) ≡ κ s
invariant 0F s = refl
invariant 1F 0F = refl
invariant 1F 1F = refl

two : norm K κ invariant 0F ≡ + 2 / 1
two = refl
