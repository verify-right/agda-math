------------------------------------------------------------------------
-- Quadratic orders R[ω] with ω² = t ω − n
--
-- Elements a + b ω, multiplied using ω² = t ω − n.  The conjugate of ω
-- is t − ω (the other root of X² − t X + n), so
--
--   conj (a + b ω) = (a + t b) − b ω,
--   norm (a + b ω) = a² + t a b + n b²  = (a + b ω)(a + b ω̄).
--
--   * conj-norm : x · conj x = norm x;
--   * norm-*    : norm (x y) = norm x · norm y.
--
-- Special cases: R[√d] (t = 0, n = −d; Ring.QuadraticExtension, which
-- predates this module) and the Eisenstein integers ℤ[ω], ω² = −ω − 1
-- (t = −1, n = 1, norm a² − a b + b²).
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 1, §4 (ℤ[ω]) and Chapter 9, §1.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Ring.QuadraticOrder {c ℓ} (R : CommutativeRing c ℓ)
  (t n : CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base using (+_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

infix 5 _+ω_
record Q : Set c where
  constructor _+ω_
  field re im : Carrier
open Q public

infix 4 _≋_
_≋_ : Q → Q → Set ℓ
x ≋ y = (re x ≈ re y) × (im x ≈ im y)

infixl 7 _⊗_
_⊗_ : Q → Q → Q
(a +ω b) ⊗ (a′ +ω b′) = (a * a′ - n * (b * b′)) +ω (a * b′ + b * a′ + t * (b * b′))

conj : Q → Q
conj (a +ω b) = (a + t * b) +ω (- b)

norm : Q → Carrier
norm (a +ω b) = a * a + t * (a * b) + n * (b * b)

conj-norm : ∀ x → (x ⊗ conj x) ≋ (norm x +ω 0#)
conj-norm (a +ω b) =
  solve 4 (λ T N a b → a :* (a :+ T :* b) :- N :* (b :* (:- b))
                     := a :* a :+ T :* (a :* b) :+ N :* (b :* b)) refl t n a b ,
  solve 4 (λ T N a b → a :* (:- b) :+ b :* (a :+ T :* b) :+ T :* (b :* (:- b))
                     := con (+ 0)) refl t n a b

norm-* : ∀ x y → norm (x ⊗ y) ≈ norm x * norm y
norm-* (a +ω b) (a′ +ω b′) = solve 6 (λ T N a b a′ b′ →
    let u = a :* a′ :- N :* (b :* b′)
        v = a :* b′ :+ b :* a′ :+ T :* (b :* b′)
    in u :* u :+ T :* (u :* v) :+ N :* (v :* v)
       := (a :* a :+ T :* (a :* b) :+ N :* (b :* b))
          :* (a′ :* a′ :+ T :* (a′ :* b′) :+ N :* (b′ :* b′)))
  refl t n a b a′ b′
