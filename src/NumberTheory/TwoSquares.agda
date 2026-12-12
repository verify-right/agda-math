------------------------------------------------------------------------
-- A prime dividing x² + 1 is a sum of two squares
--
-- Let p be prime with p ∣ x² + 1 and let g = gcd(p, x + i) in ℤ[i].
-- N(g) divides N(p) = p², so N(g) ∈ {1, p, p²}
-- (NumberTheory.SquareDivisors).
--
--   * N(g) = 1: g is a unit and g = s p + t (x + i).  Multiplying
--     conj g · g = 1 by x − i gives p ∣ x − i, since (x − i)(x + i) = x² + 1.
--   * N(g) = p²: p = k g with N(k) = 1, so g = conj k · p and p ∣ x + i.
--
-- Both cases contradict p ∤ x ± i (the imaginary part ±1 is not a
-- multiple of p > 1).  Hence N(g) = p, and g = a + b i gives a² + b² = p.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 8, §3, Proposition 8.3.1 and the proof
-- via ℤ[i]; Mathlib `Nat.Prime.sq_add_sq` (Mathlib/NumberTheory/SumTwoSquares.lean).
-- This module takes the square root x of −1 modulo p as input; the
-- squares are then computed by the Gaussian Euclidean algorithm.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.TwoSquares where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; ∣_∣; _*_; _+_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Base as ℕ
open ℕ using (ℕ; nonTrivial⇒nonZero)
open import Data.Nat.Divisibility as ℕD using (divides)
open import Data.Nat.Primality using (Prime; prime)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import NumberTheory.GaussianDivision using (module G)
open G using (Q; _+√_; re; im; norm; _⊗_; _⊕_; conj; one; _≋_; quadraticRing)
open import NumberTheory.GaussianGCD
open import NumberTheory.SquareDivisors using (square-divisors)
open import Algebra.Bundles using (CommutativeRing)
module QR = CommutativeRing quadraticRing
open import Relation.Binary.Reasoning.Setoid QR.setoid
open import Ring.IntegerSolver quadraticRing
  using (solve; _:=_; _:+_; _:*_; con)

ι : ℤ → Q
ι n = n +√ + 0

private
  norm-law : ∀ x y → norm (x +√ y) ≡ x * x + y * y
  norm-law x y = law x y
    where
    law : ∀ x y → x * x ℤ.- (ℤ.- + 1) * (y * y) ≡ x * x + y * y
    law = solve-∀

  size-* : ∀ x y → size (x ⊗ y) ≡ size x ℕ.* size y
  size-* x y = ℤP.+-injective (begin′)
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
      renaming (begin_ to begin′′_; _∎ to _∎′)
    begin′ : + size (x ⊗ y) ≡ + (size x ℕ.* size y)
    begin′ = trans (sym (norm-size (x ⊗ y)))
      (trans (G.norm-* x y)
        (trans (cong₂ _*_ (norm-size x) (norm-size y))
          (sym (ℤP.pos-* (size x) (size y)))))

  size-cong : ∀ {x y} → x ≋ y → size x ≡ size y
  size-cong eq = cong ∣_∣ (G.norm-cong eq)

-- Divisibility in ℤ[i] gives divisibility of norms.
size-∣ : ∀ {g y} → g ∣ y → size g ℕD.∣ size y
size-∣ {g} {y} (k , y≋) = divides (size k) (trans (size-cong y≋) (size-* k g))

size-ι : ∀ p → size (ι (+ p)) ≡ p ℕ.* p
size-ι p = ℤP.+-injective (trans (sym (norm-size (ι (+ p))))
  (trans (norm-law (+ p) (+ 0)) (trans (law (+ p)) (sym (ℤP.pos-* p p)))))
  where
  law : ∀ x → x * x + + 0 * + 0 ≡ x * x
  law = solve-∀

-- A unit: norm 1 means conj k · k = 1.
unit : ∀ k → size k ≡ 1 → (conj k ⊗ k) ≋ one
unit k s≡1 = QR.trans (QR.*-comm (conj k) k)
  (QR.trans (G.conj-norm k) (trans (trans (norm-size k) (cong +_ s≡1)) refl , refl))

-- p > 1 does not divide a + b i when |b| = 1.
not-divides : ∀ p a b → ∣ b ∣ ≡ 1 → ι (+ p) ∣ (a +√ b) → p ≡ 1
not-divides p a b b1 (k , _ , im≡) = ℕD.∣1⇒≡1 (divides ∣ im k ∣ (begin))
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  law : ∀ r j p → r * + 0 + j * p ≡ j * p
  law = solve-∀
  begin : 1 ≡ ∣ im k ∣ ℕ.* p
  begin = trans (sym b1) (trans (cong ∣_∣ (trans im≡ (law (re k) (im k) (+ p))))
            (ℤP.abs-* (im k) (+ p)))

private
  prime≢1 : ∀ {p} → Prime p → p ≡ 1 → ⊥
  prime≢1 (prime _) = ℕ.nonTrivial⇒≢1

  prime-nonZero : ∀ {p} → Prime p → ℕ.NonZero p
  prime-nonZero {p} (prime _) = nonTrivial⇒nonZero p

  regroup₁ : ∀ y c s P t z →
    (y ⊗ (c ⊗ (s ⊗ P ⊕ t ⊗ z))) ≋ ((y ⊗ c ⊗ s) ⊗ P ⊕ c ⊗ t ⊗ (y ⊗ z))
  regroup₁ = solve 6 (λ y c s P t z →
    y :* (c :* (s :* P :+ t :* z)) := (y :* c :* s) :* P :+ c :* t :* (y :* z)) QR.refl

  regroup₂ : ∀ a P c t n → (a ⊗ P ⊕ c ⊗ t ⊗ (n ⊗ P)) ≋ ((a ⊕ c ⊗ t ⊗ n) ⊗ P)
  regroup₂ = solve 5 (λ a P c t n →
    a :* P :+ c :* t :* (n :* P) := (a :+ c :* t :* n) :* P) QR.refl

module FromGCD (p : ℕ) (pp : Prime p) (x m : ℤ) (root : x * x + + 1 ≡ m * + p)
  (G₀ : GCD (ι (+ p)) (x +√ + 1)) where

  private
    P   = ι (+ p)
    x+i = x +√ + 1
    x-i = x +√ - + 1
    open GCD G₀

    p≢1 : p ≡ 1 → ⊥
    p≢1 = prime≢1 pp

    -- (x − i)(x + i) = m p.
    product : (x-i ⊗ x+i) ≋ (ι m ⊗ P)
    product = trans (law₁ x) (trans root (sym (law₄ m (+ p)))) , trans (law₂ x) (sym (law₃ m (+ p)))
      where
      law₁ : ∀ x → x * x + (ℤ.- + 1) * (ℤ.- + 1 * + 1) ≡ x * x + + 1
      law₁ = solve-∀
      law₂ : ∀ x → x * + 1 + ℤ.- + 1 * x ≡ + 0
      law₂ = solve-∀
      law₃ : ∀ m p → m * + 0 + + 0 * p ≡ + 0
      law₃ = solve-∀
      law₄ : ∀ m p → m * p + ℤ.- + 1 * (+ 0 * + 0) ≡ m * p
      law₄ = solve-∀

    case-unit : size g ≡ 1 → ⊥
    case-unit s≡1 = p≢1 (not-divides p x (- + 1) refl (witness , eq))
      where
      c = conj g
      witness = x-i ⊗ c ⊗ s ⊕ c ⊗ t ⊗ ι m
      eq : x-i ≋ (witness ⊗ P)
      eq = begin
        x-i                                   ≈⟨ QR.sym (QR.*-identityʳ x-i) ⟩
        x-i ⊗ one                             ≈⟨ QR.*-cong (QR.refl {x-i}) (QR.sym (unit g s≡1)) ⟩
        x-i ⊗ (c ⊗ g)                         ≈⟨ QR.*-cong (QR.refl {x-i}) (QR.*-cong (QR.refl {c}) bezout) ⟩
        x-i ⊗ (c ⊗ (s ⊗ P ⊕ t ⊗ x+i))         ≈⟨ regroup₁ x-i c s P t x+i ⟩
        (x-i ⊗ c ⊗ s) ⊗ P ⊕ c ⊗ t ⊗ (x-i ⊗ x+i)
          ≈⟨ QR.+-cong (QR.refl {(x-i ⊗ c ⊗ s) ⊗ P}) (QR.*-cong (QR.refl {c ⊗ t}) product) ⟩
        (x-i ⊗ c ⊗ s) ⊗ P ⊕ c ⊗ t ⊗ (ι m ⊗ P) ≈⟨ regroup₂ (x-i ⊗ c ⊗ s) P c t (ι m) ⟩
        witness ⊗ P                           ∎

    case-square : size g ≡ p ℕ.* p → ⊥
    case-square s≡pp = p≢1 (not-divides p x (+ 1) refl (∣-trans {P} {g} {x+i} P∣g right))
      where
      k = proj₁ left
      p≋kg = proj₂ left
      instance _ = prime-nonZero pp
      instance _ = ℕP.m*n≢0 p p
      k1 : size k ≡ 1
      k1 = ℕP.*-cancelʳ-≡ (size k) 1 (p ℕ.* p) (begin′)
        where
        begin′ : size k ℕ.* (p ℕ.* p) ≡ 1 ℕ.* (p ℕ.* p)
        begin′ = trans (cong (size k ℕ.*_) (sym s≡pp))
          (trans (sym (size-* k g))
            (trans (sym (size-cong {P} {k ⊗ g} p≋kg))
              (trans (size-ι p) (sym (ℕP.*-identityˡ (p ℕ.* p))))))
      P∣g : P ∣ g
      P∣g = conj k , (begin
        g                 ≈⟨ QR.sym (QR.*-identityˡ g) ⟩
        one ⊗ g           ≈⟨ QR.*-cong (QR.sym (unit k k1)) (QR.refl {g}) ⟩
        (conj k ⊗ k) ⊗ g  ≈⟨ QR.*-assoc (conj k) k g ⟩
        conj k ⊗ (k ⊗ g)  ≈⟨ QR.*-cong (QR.refl {conj k}) (QR.sym p≋kg) ⟩
        conj k ⊗ P        ∎)

    pick : size g ≡ 1 ⊎ size g ≡ p ⊎ size g ≡ p ℕ.* p → size g ≡ p
    pick (inj₁ s≡1)         = ⊥-elim (case-unit s≡1)
    pick (inj₂ (inj₁ s≡p))  = s≡p
    pick (inj₂ (inj₂ s≡pp)) = ⊥-elim (case-square s≡pp)

    norm-g : size g ≡ p
    norm-g = pick (square-divisors pp (subst (size g ℕD.∣_) (size-ι p) (size-∣ left)))

  squares : Σ[ a ∈ ℤ ] Σ[ b ∈ ℤ ] a * a + b * b ≡ + p
  squares = re g , im g ,
    trans (sym (norm-law (re g) (im g))) (trans (norm-size g) (cong +_ norm-g))

-- p = a² + b² with a + b i = gcd(p, x + i).
two-squares : ∀ p → Prime p → ∀ x m → x * x + + 1 ≡ m * + p →
              Σ[ a ∈ ℤ ] Σ[ b ∈ ℤ ] a * a + b * b ≡ + p
two-squares p pp x m root =
  FromGCD.squares p pp x m root (gcd (ι (+ p)) (x +√ + 1))
