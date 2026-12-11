{-# OPTIONS --safe --without-K #-}
-- Root bounds through a ring homomorphism into a domain.
--
-- Let φ : S → D preserve +, · and 0, where D has no zero divisors. For a
-- polynomial f over S of degree ≤ d whose image φ(f) is not the zero
-- polynomial, and points x₁, …, x_m ∈ S whose images φ(xᵢ) are pairwise
-- distinct,
--   all f(xᵢ) = 0  ⇒  m ≤ d                              (`roots-bound`),
-- and likewise when only φ(f(xᵢ)) = 0             (`residual-roots-bound`).
-- Proof: φ(f(x)) = φ(f)(φ(x)) (`eval-map`), so the φ(xᵢ) are distinct roots
-- of φ(f); apply `Polynomial.Roots.IntegralDomain.roots-bound` in D.
-- Main instance: S = Galois ring GR(p^k, r) (e.g. ℤ/p^k), φ = reduction to
-- the residue field. "Unit-separated" points (pairwise differences are
-- units) are exactly points with distinct residues, and φ(f) ≠ 0 means f is
-- not divisible by p (e.g. f primitive). This gives the Schwartz–Zippel
-- base case for sumcheck over Galois rings. S itself need not be a domain.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ReductionRootBound {c₁ ℓ₁ c₂ ℓ₂} (S : CommutativeRing c₁ ℓ₁) (D : CommutativeRing c₂ ℓ₂) where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
module S = CommutativeRing S
module D = CommutativeRing D
import Polynomial.Dense S as PS
import Polynomial.Dense D as PD
import Polynomial.Roots D as RD

module _ (φ : S.Carrier → D.Carrier)
  (φ-cong : ∀ {a b} → a S.≈ b → φ a D.≈ φ b)
  (φ-+ : ∀ a b → φ (a S.+ b) D.≈ φ a D.+ φ b)
  (φ-* : ∀ a b → φ (a S.* b) D.≈ φ a D.* φ b)
  (φ-0 : φ S.0# D.≈ D.0#) where

  mapP : ∀ {n} → PS.Poly n → PD.Poly n
  mapP (PS.con a) = PD.con (φ a)
  mapP (a PS.▹ p) = φ a PD.▹ mapP p

  eval-map : ∀ {n} (p : PS.Poly n) x → φ (PS.eval p x) D.≈ PD.eval (mapP p) (φ x)
  eval-map (PS.con a) x = D.refl
  eval-map (a PS.▹ p) x = D.trans (φ-+ a _) (D.+-cong D.refl (D.trans (φ-* x _) (D.*-cong D.refl (eval-map p x))))

  module _ (no-zero-divisors : ∀ a b → a D.* b D.≈ D.0# → a D.≈ D.0# ⊎ b D.≈ D.0#) where
    open RD.IntegralDomain no-zero-divisors using () renaming (roots-bound to domain-bound)

    -- Points where f vanishes modulo the kernel of φ.
    residual-roots-bound : ∀ {d} (f : PS.Poly d) → (RD.Zero (mapP f) → ⊥) → (xs : List S.Carrier) →
      RD.Distinct (map φ xs) → All (λ x → φ (PS.eval f x) D.≈ D.0#) xs → length xs ≤ d
    residual-roots-bound f nonzero xs distinct roots = P.subst (_≤ _) (length-map φ xs)
      (domain-bound (mapP f) nonzero (map φ xs) distinct (images xs roots))
      where
      images : ∀ ys → All (λ x → φ (PS.eval f x) D.≈ D.0#) ys → All (λ y → PD.eval (mapP f) y D.≈ D.0#) (map φ ys)
      images [] [] = []
      images (y ∷ ys) (r ∷ rs) = D.trans (D.sym (eval-map f y)) r ∷ images ys rs

    roots-bound : ∀ {d} (f : PS.Poly d) → (RD.Zero (mapP f) → ⊥) → (xs : List S.Carrier) →
      RD.Distinct (map φ xs) → All (λ x → PS.eval f x S.≈ S.0#) xs → length xs ≤ d
    roots-bound f nonzero xs distinct roots =
      residual-roots-bound f nonzero xs distinct (All.map (λ r → D.trans (φ-cong r) φ-0) roots)
