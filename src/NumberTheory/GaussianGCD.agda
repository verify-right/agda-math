------------------------------------------------------------------------
-- Greatest common divisors in the Gaussian integers
--
-- ℤ[i] with size N(x) = re² + im² is a Euclidean ring
-- (NumberTheory.GaussianDivision), so Algebra.EuclideanGCD gives, for all
-- a, b, a common divisor g = s a + t b that every common divisor divides.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 1, §4 (ℤ[i] is a principal ideal
-- domain).  Mathlib: `GaussianInt.instEuclideanDomain`.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.GaussianGCD where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _*_; _+_; _≤_)
import Data.Integer.Properties as ℤP
import Data.Nat.Base as ℕ
open ℕ using (ℕ; suc; zero)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

open import NumberTheory.GaussianDivision
open G using (Q; _+√_; re; im; norm; _⊗_; _⊕_; quadraticRing)

private
  square : ∀ x → x * x ≡ + (∣ x ∣ ℕ.* ∣ x ∣)
  square (+ m)    = sym (ℤP.pos-* m m)
  square -[1+ m ] = refl

  sum-of-squares : ∀ x y → x * x + y * y ≡ + (∣ x ∣ ℕ.* ∣ x ∣ ℕ.+ ∣ y ∣ ℕ.* ∣ y ∣)
  sum-of-squares x y = trans (cong₂ _+_ (square x) (square y)) (sym (ℤP.pos-+ (∣ x ∣ ℕ.* ∣ x ∣) (∣ y ∣ ℕ.* ∣ y ∣)))

  norm-law : ∀ x y → norm (x +√ y) ≡ x * x + y * y
  norm-law x y = law x y
    where
    open import Data.Integer.Tactic.RingSolver using (solve-∀)
    law : ∀ x y → x * x ℤ.- (ℤ.- + 1) * (y * y) ≡ x * x + y * y
    law = solve-∀

-- The norm as a natural number.
size : Q → ℕ
size x = ∣ norm x ∣

norm-size : ∀ x → norm x ≡ + size x
norm-size (x +√ y) = trans e (cong +_ (sym (cong ∣_∣ e)))
  where
  e = trans (norm-law x y) (sum-of-squares x y)

size-zero : ∀ b → size b ≡ 0 → (b G.≋ G.zeroQ)
size-zero (x +√ y) s≡0 = zero-of (∣ x ∣) x refl sx , zero-of (∣ y ∣) y refl sy
  where
  total : ∣ x ∣ ℕ.* ∣ x ∣ ℕ.+ ∣ y ∣ ℕ.* ∣ y ∣ ≡ 0
  total = trans (cong ∣_∣ (sym (trans (norm-law x y) (sum-of-squares x y)))) s≡0
  sx : ∣ x ∣ ℕ.* ∣ x ∣ ≡ 0
  sx = ℕP.m+n≡0⇒m≡0 _ total
  sy : ∣ y ∣ ℕ.* ∣ y ∣ ≡ 0
  sy = ℕP.m+n≡0⇒n≡0 (∣ x ∣ ℕ.* ∣ x ∣) total
  zero-of : ∀ m z → ∣ z ∣ ≡ m → m ℕ.* m ≡ 0 → z ≡ + 0
  zero-of zero    z eq _  = ℤP.∣i∣≡0⇒i≡0 eq
  zero-of (suc m) z eq ()

private
  half : ∀ s n → 2 ℕ.* s ℕ.≤ suc n → s ℕ.< suc n
  half zero    n _ = ℕ.s≤s ℕ.z≤n
  half (suc s) n p = ℕP.<-≤-trans (ℕP.m<m+n (suc s) (ℕ.s≤s ℕ.z≤n))
                       (subst (ℕ._≤ suc n) (cong (suc s ℕ.+_) (ℕP.+-identityʳ (suc s))) p)

Divides : Q → Q → Set
Divides a b = Data.Product.Base.Σ Q λ q → Data.Product.Base.Σ Q λ r →
                (a G.≋ ((q ⊗ b) ⊕ r)) Data.Product.Base.× (size r ℕ.< size b)

divide : ∀ a b → size b ≢ 0 → Divides a b
divide a b nz = divide′ (size b) refl nz
  where
  divide′ : ∀ m → size b ≡ m → m ≢ 0 → Divides a b
  divide′ zero    _  nz = Data.Empty.⊥-elim (nz refl)
    where import Data.Empty
  divide′ (suc k) eq _  =
    quotient , remainder , (division-re , division-im) ,
    subst (size remainder ℕ.<_) (sym eq) (half (size remainder) k bound)
    where
    nb : norm b ≡ + suc k
    nb = trans (norm-size b) (cong +_ eq)
    open Division a b k nb
    bound : 2 ℕ.* size remainder ℕ.≤ suc k
    bound = ℤP.drop‿+≤+ (subst₂′ remainder-small)
      where
      subst₂′ : + 2 * norm remainder ≤ norm b → + (2 ℕ.* size remainder) ≤ + suc k
      subst₂′ p = subst₂ _≤_
        (trans (cong (+ 2 *_) (norm-size remainder)) (sym (ℤP.pos-* 2 (size remainder))))
        nb p
        where open import Relation.Binary.PropositionalEquality using (subst₂)

open import Algebra.EuclideanGCD quadraticRing size size-zero divide public
