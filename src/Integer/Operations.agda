{-# OPTIONS --safe --without-K #-}
-- Elementary operations on integer matrices with their inverses:
-- the Bézout block of (a, b), elimination by a multiple, row addition,
-- the swap and the unit -1.
module Integer.Operations where

open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _-_; _+_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; trans; sym; cong)
open import Integer.Bezout public
open import Matrix.Block ZP.+-*-commutativeRing using (Block; block; _∘_; one; _≈ᴮ_)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Pair; Unit)

private
  b₁ : ∀ s t a′ b′ → a′ * s + (- t) * (- b′) ≡ s * a′ + t * b′
  b₁ = solve-∀
  b₂ : ∀ t a′ → a′ * t + (- t) * a′ ≡ + 0
  b₂ = solve-∀
  b₃ : ∀ s b′ → b′ * s + s * (- b′) ≡ + 0
  b₃ = solve-∀
  b₄ : ∀ s t a′ b′ → b′ * t + s * a′ ≡ s * a′ + t * b′
  b₄ = solve-∀
  f₂ : ∀ s t → s * (- t) + t * s ≡ + 0
  f₂ = solve-∀
  f₃ : ∀ a′ b′ → (- b′) * a′ + a′ * b′ ≡ + 0
  f₃ = solve-∀
  f₄ : ∀ s t a′ b′ → (- b′) * (- t) + a′ * s ≡ s * a′ + t * b′
  f₄ = solve-∀

-- [[s, t], [-b′, a′]] with inverse [[a′, -t], [b′, s]].
bezout-pair : ∀ a b → Bezout a b → Pair
bezout-pair a b (bezout g a′ b′ s t _ _ u) = record
  { forward = block s t (- b′) a′
  ; backward = block a′ (- t) b′ s
  ; back-forth = record { ≈a = trans (b₁ s t a′ b′) u ; ≈b = b₂ t a′ ; ≈c = b₃ s b′ ; ≈d = trans (b₄ s t a′ b′) u }
  ; forth-back = record { ≈a = u ; ≈b = f₂ s t ; ≈c = f₃ a′ b′ ; ≈d = trans (f₄ s t a′ b′) u }
  }

-- The Bézout block sends (a, b) to (g, 0).
bezout-top : ∀ {a b} (B : Bezout a b) → Bezout.s B * a + Bezout.t B * b ≡ + Bezout.gcd B
bezout-top (bezout g a′ b′ s t refl refl u) = trans (lemma s t (+ g) a′ b′) (trans (cong ((+ g) *_) u) (ZP.*-identityʳ (+ g)))
  where
  lemma : ∀ s t g a′ b′ → s * (g * a′) + t * (g * b′) ≡ g * (s * a′ + t * b′)
  lemma = solve-∀

bezout-bottom : ∀ {a b} (B : Bezout a b) → (- Bezout.b′ B) * a + Bezout.a′ B * b ≡ + 0
bezout-bottom (bezout g a′ b′ s t refl refl u) = lemma (+ g) a′ b′
  where
  lemma : ∀ g a′ b′ → (- b′) * (g * a′) + a′ * (g * b′) ≡ + 0
  lemma = solve-∀

-- [[1, 0], [-q, 1]]: subtract q times row p from row q.
eliminate-pair : ℤ → Pair
eliminate-pair q = record
  { forward = block (+ 1) (+ 0) (- q) (+ 1)
  ; backward = block (+ 1) (+ 0) q (+ 1)
  ; back-forth = record { ≈a = ea q ; ≈b = eb q ; ≈c = l q ; ≈d = ed q }
  ; forth-back = record { ≈a = ea′ q ; ≈b = eb′ q ; ≈c = l′ q ; ≈d = ed′ q }
  }
  where
  ea : ∀ q → + 1 * + 1 + + 0 * (- q) ≡ + 1
  ea = solve-∀
  eb : ∀ q → + 1 * + 0 + + 0 * + 1 ≡ + 0
  eb = solve-∀
  l : ∀ q → q * + 1 + + 1 * (- q) ≡ + 0
  l = solve-∀
  ed : ∀ q → q * + 0 + + 1 * + 1 ≡ + 1
  ed = solve-∀
  ea′ : ∀ q → + 1 * + 1 + + 0 * q ≡ + 1
  ea′ = solve-∀
  eb′ : ∀ q → + 1 * + 0 + + 0 * + 1 ≡ + 0
  eb′ = solve-∀
  l′ : ∀ q → (- q) * + 1 + + 1 * q ≡ + 0
  l′ = solve-∀
  ed′ : ∀ q → (- q) * + 0 + + 1 * + 1 ≡ + 1
  ed′ = solve-∀

-- [[1, 1], [0, 1]]: add row q to row p.
add-pair : Pair
add-pair = record
  { forward = block (+ 1) (+ 1) (+ 0) (+ 1)
  ; backward = block (+ 1) (- + 1) (+ 0) (+ 1)
  ; back-forth = record { ≈a = refl ; ≈b = refl ; ≈c = refl ; ≈d = refl }
  ; forth-back = record { ≈a = refl ; ≈b = refl ; ≈c = refl ; ≈d = refl }
  }

swap-pair : Pair
swap-pair = record
  { forward = block (+ 0) (+ 1) (+ 1) (+ 0)
  ; backward = block (+ 0) (+ 1) (+ 1) (+ 0)
  ; back-forth = record { ≈a = refl ; ≈b = refl ; ≈c = refl ; ≈d = refl }
  ; forth-back = record { ≈a = refl ; ≈b = refl ; ≈c = refl ; ≈d = refl }
  }

minus-one : Unit
minus-one = record { unit = - + 1 ; unit⁻¹ = - + 1 ; unit-left = refl ; unit-right = refl }
