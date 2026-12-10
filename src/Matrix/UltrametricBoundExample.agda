{-# OPTIONS --safe --without-K #-}
-- The trivial absolute value on ℤ (∣0∣ = 0, otherwise 1) is ultrametric
-- with values in ℕ. For M = (3 −5; 0 7) and x = (2, −1), every entry of
-- Mx = (11, −7) has absolute value ≤ 1·1.
module Matrix.UltrametricBoundExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Nat.Base as ℕ using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Probability.Counting using (ordered)
open import Matrix.UltrametricBound ZP.+-*-semiring NP.+-*-commutativeSemiring ordered

∣_∣ : ℤ → ℕ
∣ + 0 ∣ = 0
∣ _ ∣ = 1

at-most-one : ∀ x → ∣ x ∣ ≤ 1
at-most-one (+ 0) = z≤n
at-most-one (+ ℕ.suc _) = s≤s z≤n
at-most-one -[1+ _ ] = s≤s z≤n

trivial : Ultrametric ∣_∣
trivial = record
  { nonneg = λ _ → z≤n
  ; zero-bound = λ _ → z≤n
  ; *-bound = *-bound
  ; +-bound = +-bound
  }
  where
  *-bound : ∀ x y → ∣ x ℤ.* y ∣ ≤ (∣ x ∣) ℕ.* (∣ y ∣)
  *-bound (+ 0) y = z≤n
  *-bound x (+ 0) = subst (λ z → ∣ z ∣ ≤ (∣ x ∣) ℕ.* 0) (sym (ZP.*-zeroʳ x)) z≤n
  *-bound x@(+ ℕ.suc _) y@(+ ℕ.suc _) = at-most-one (x ℤ.* y)
  *-bound x@(+ ℕ.suc _) y@(-[1+ _ ]) = at-most-one (x ℤ.* y)
  *-bound x@(-[1+ _ ]) y@(+ ℕ.suc _) = at-most-one (x ℤ.* y)
  *-bound x@(-[1+ _ ]) y@(-[1+ _ ]) = at-most-one (x ℤ.* y)

  +-bound : ∀ {b} x y → ∣ x ∣ ≤ b → ∣ y ∣ ≤ b → ∣ x ℤ.+ y ∣ ≤ b
  +-bound (+ 0) y _ hy = subst (λ z → ∣ z ∣ ≤ _) (sym (ZP.+-identityˡ y)) hy
  +-bound x@(+ ℕ.suc _) y hx _ = NP.≤-trans (at-most-one (x ℤ.+ y)) hx
  +-bound x@(-[1+ _ ]) y hx _ = NP.≤-trans (at-most-one (x ℤ.+ y)) hx

M : Fin 2 → Fin 2 → ℤ
M zero zero = + 3
M zero (suc zero) = -[1+ 4 ]
M (suc zero) zero = + 0
M (suc zero) (suc zero) = + 7

x : Fin 2 → ℤ
x zero = + 2
x (suc zero) = -[1+ 0 ]

bound : ∀ i → ∣ _ ∣ ≤ 1
bound = mulVec-bound trivial M x {1} {1} z≤n z≤n (λ i j → at-most-one (M i j)) (λ j → at-most-one (x j))
