{-# OPTIONS --safe --without-K #-}
-- Unit-separated roots over ℤ/4 and ℤ/8, and counterexamples without unit
-- differences. A polynomial a ▹ p evaluates to a + x·p(x).
--  * 2X over ℤ/4 has the roots 0 and 2 although its degree is 1; the
--    difference 2 is not a unit (`two-not-unit`).
--  * X² − 1 = 7 + X² over ℤ/8 has the four roots 1, 3, 5, 7.
--  * 2X² + 2X = 2X(X − 1) over ℤ/4 is nonzero, vanishes at the unit-separated
--    nodes 0 and 1 (2 roots ≤ degree 2) and is ≡ 0 mod 2, so
--    `Algebra.ReductionRootBound` with φ = reduction mod 2 does not apply.
module Algebra.UnitRootsExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F; 7F)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base using (_≤_; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Ring.FiniteTable

ℤ4 : CommutativeRing _ _
ℤ4 = ring (modular 3) (from-yes (laws? (modular 3)))

ℤ8 : CommutativeRing _ _
ℤ8 = ring (modular 7) (from-yes (laws? (modular 7)))

module Z4 where
  open import Polynomial.DenseLaws ℤ4 using (Poly; eval; con; _▹_)
  open import Algebra.UnitRoots ℤ4 using (UnitDiff; UnitSeparated; roots-bound)
  open import Polynomial.Roots ℤ4 using (Zero)

  twoX : Poly 1
  twoX = 0F ▹ con 2F

  roots-0-and-2 : (eval twoX 0F ≡ 0F) × (eval twoX 2F ≡ 0F)
  roots-0-and-2 = refl , refl

  two-not-unit : UnitDiff 0F 2F → ⊥
  two-not-unit (0F , ())
  two-not-unit (1F , ())
  two-not-unit (2F , ())
  two-not-unit (3F , ())

  -- 2X² + 2X
  twoXX : Poly 2
  twoXX = 0F ▹ 2F ▹ con 2F

  vanishes : (eval twoXX 0F ≡ 0F) × (eval twoXX 1F ≡ 0F)
  vanishes = refl , refl

  nonzero : Zero twoXX → ⊥
  nonzero (_ , () , _)

  nodes : List (Fin 4)
  nodes = 0F ∷ 1F ∷ []

  unit-01 : UnitSeparated nodes
  unit-01 = ((1F , refl) ∷ []) ∷ [] ∷ []

  bound : length nodes ≤ 2
  bound = roots-bound twoXX nonzero nodes unit-01 (refl ∷ refl ∷ [])

module Z8 where
  open import Polynomial.DenseLaws ℤ8 using (Poly; eval; con; _▹_)

  xx-1 : Poly 2
  xx-1 = 7F ▹ 0F ▹ con 1F

  four-roots : (eval xx-1 1F ≡ 0F) × (eval xx-1 3F ≡ 0F) × (eval xx-1 5F ≡ 0F) × (eval xx-1 7F ≡ 0F)
  four-roots = refl , refl , refl , refl
