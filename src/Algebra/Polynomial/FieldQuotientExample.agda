{-# OPTIONS --safe --without-K #-}
-- 𝔽₄₉ = 𝔽₇[X]/(X² + 1).
-- X² + 1 has no root in 𝔽₇ (−1 is not a square mod 7), so it is
-- irreducible (`irreducible`, by `small-irreducible`). Every element not
-- divisible by X² + 1 is invertible; 2 + 3X has inverse 5 + 3X, since
-- (2 + 3X)(5 + 3X) = 10 + 21X + 9X² ≡ 3 + 2X² ≡ 1 modulo X² + 1.
-- CRT in 𝔽₇[X]: X − 1 and X − 2 are coprime, and `crt` lifts the residues
-- (3, 5) to a polynomial taking the values 3 at 1 and 5 at 2.
module Algebra.Polynomial.FieldQuotientExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬?)
open import Relation.Nullary.Decidable using (from-yes; from-no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing; _*_; 1#)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl
inverse 2F _ = 4F , refl
inverse 3F _ = 5F , refl
inverse 4F _ = 2F , refl
inverse 5F _ = 3F , refl
inverse 6F _ = 6F , refl

open import Algebra.Polynomial.Base isCommutativeRing
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ hiding (module Domain)
open import Algebra.Polynomial.Roots isCommutativeRing _≟_ using (lin)
open import Algebra.Polynomial.Euclid isCommutativeRing _≟_ inverse
open import Algebra.Polynomial.Congruence isCommutativeRing
open import Algebra.Polynomial.FieldQuotient isCommutativeRing _≟_ inverse

f : Poly
f = 1F ∷ 0F ∷ 1F ∷ []

f-degree : Degree f 2
f-degree = degree-at (λ ()) λ { (Data.Nat.Base.suc (Data.Nat.Base.suc (Data.Nat.Base.suc n))) _ → refl
                            ; (Data.Nat.Base.suc (Data.Nat.Base.suc Data.Nat.Base.zero)) (s≤s (s≤s ()))
                            ; (Data.Nat.Base.suc Data.Nat.Base.zero) (s≤s ()) }
  where import Data.Nat.Base

irreducible : Irreducible f 1
irreducible = small-irreducible f-degree (s≤s z≤n) (from-yes (all? λ r → ¬? (eval f r ≟ 0F)))

a : Poly
a = 2F ∷ 3F ∷ []

a⁻¹ : Poly
a⁻¹ = proj₁ (field-inverse irreducible (from-no (divides? f a f-degree)))

-- The computed inverse represents 5 + 3X.
inverse-value : a⁻¹ ≈[ f ] (5F ∷ 3F ∷ [])
inverse-value = mod (from-yes (divides? f (a⁻¹ +ₚ (-ₚ (5F ∷ 3F ∷ []))) f-degree))

inverse-law : a⁻¹ *ₚ a ≈[ f ] const 1F
inverse-law = proj₂ (field-inverse irreducible (from-no (divides? f a f-degree)))

-- CRT for X − 1 and X − 2.
coprime-lin : Coprime (lin 1F) (lin 2F)
coprime-lin = coprime (gcd (lin 1F) (lin 2F)) (from-yes-degree)
  where
  from-yes-degree : Degree (GCD.g (gcd (lin 1F) (lin 2F))) 0
  from-yes-degree = degree-at (λ ()) λ { (Data.Nat.Base.suc n) _ → refl }
    where import Data.Nat.Base

lift : Poly
lift = proj₁ (crt coprime-lin (const 3F) (const 5F))

lift-values : eval lift 1F ≡ 3F
lift-values = refl

lift-values′ : eval lift 2F ≡ 5F
lift-values′ = refl

-- X³ ≡ −X modulo X² + 1: the canonical representative of X³ is 6X.
cube : proj₁ (reduce f-degree (0F ∷ 0F ∷ 0F ∷ 1F ∷ [])) ≈ₚ (0F ∷ 6F ∷ [])
cube = from-yes (proj₁ (reduce f-degree (0F ∷ 0F ∷ 0F ∷ 1F ∷ [])) ≈? (0F ∷ 6F ∷ []))

-- Hermite interpolation in 𝔽₇[X]: x ≡ 3 + 4(X − 1) mod (X − 1)² and
-- x ≡ 5 mod (X − 2). Then x(1) = 3 and x(2) = 5.
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)

nodes : Nodes
nodes = node 1F 2 (6F ∷ 4F ∷ []) (node 2F 1 (5F ∷ []) [])

hermite-x : Poly
hermite-x = proj₁ (hermite nodes (((λ ()) ∷ []) ∷ [] ∷ []))

value-1 : eval hermite-x 1F ≡ 3F
value-1 = refl

value-2 : eval hermite-x 2F ≡ 5F
value-2 = refl
