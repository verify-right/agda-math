------------------------------------------------------------------------
-- 3-typical Witt vectors of length two form a ring over every ring
--
-- For p = 3 the carry is P₃(x, y) = ((x + y)³ − x³ − y³)/3 = x²y + xy²:
--
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − (a₀²b₀ + a₀b₀²)),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀ b₀, a₀³ b₁ + b₀³ a₁ + 3 a₁ b₁),
--   ⊖ (a₀, a₁)          = (−a₀, −a₁)    (P₃(a, −a) = 0).
--
-- As for p = 2 (Algebra.WittTwoTwo) the ring is Algebra.WittPairs for
-- this carry, whose laws are integer polynomial identities, so W₂ is a commutative ring over every R
-- (`witt-ring`), and the ghost map (a₀, a₀³ + 3a₁) is a ring
-- homomorphism; Teichmüller lifts multiply (`teich-⊗`) and V is
-- additive (`V-⊕`).  Over 𝔽₃ this is ℤ/9.
--
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Algebra.WittTwoThree {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Algebra.WittPairs R public using (W; ⟨_,_⟩; w₀; w₁; _≋_)
open import Algebra.WittPairs R using (IsCarry; Cocycle; module Ring)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con; Polynomial)

three : Carrier
three = 1# + 1# + 1#

private
  T : ∀ {n} → Polynomial n
  T {n} = con {n} (+ 1) :+ con (+ 1) :+ con (+ 1)
  P : ∀ {n} → Polynomial n → Polynomial n → Polynomial n
  P {n} x y = x :* x :* y :+ x :* y :* y
  Φ : ∀ {n} → Polynomial n → Polynomial n
  Φ {n} x = x :* x :* x

isCarry : IsCarry three (λ a → a * a * a) (λ a b → a * a * b + a * b * b)
isCarry = record
  { Φ-cong = λ p → *-cong (*-cong p p) p
  ; Φ-* = solve 2 (λ a b → Φ (a :* b) := Φ a :* Φ b) refl
  ; Φ-1 = trans (*-identityʳ _) (*-identityʳ 1#)
  ; Φ-+ = solve 2 (λ a b → Φ (a :+ b) := Φ a :+ Φ b :+ T :* P a b) refl
  ; P-cong = λ p q → +-cong (*-cong (*-cong p p) q) (*-cong (*-cong p q) q)
  ; P-comm = solve 2 (λ a b → P a b := P b a) refl
  ; P-zero = solve 1 (λ a → P (con (+ 0)) a := con (+ 0)) refl
  ; P-scale = solve 3 (λ c a b → P (c :* a) (c :* b) := Φ c :* P a b) refl
  }

cocycle : Cocycle (λ a b → a * a * b + a * b * b)
cocycle = solve 3 (λ a b c → P a b :+ P (a :+ b) c := P b c :+ P a (b :+ c)) refl

open Ring isCarry cocycle public

⊖-formula : ∀ a₀ a₁ → (⊖ ⟨ a₀ , a₁ ⟩) ≋ ⟨ - a₀ , - a₁ ⟩
⊖-formula a₀ a₁ = refl , solve 2 (λ a b → :- b :+ P (:- a) a := :- b) refl a₀ a₁
