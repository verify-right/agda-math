{-# OPTIONS --safe --without-K #-}
-- Reed–Solomon codes are maximum distance separable.
--
-- Evaluate polynomials of degree ≤ d (k = d + 1 coefficients) at
-- unit-separated points x₁, …, xₙ of a commutative ring. If p − q is not
-- the zero polynomial, p and q agree on at most d of the points
-- (`agreement-bound`), because the agreements are roots of p − q
-- (`Algebra.UnitSeparatedRoots.roots-bound`). Hence the codewords
-- (p(x₁), …, p(xₙ)) and (q(x₁), …, q(xₙ)) differ in at least n − d =
-- n − k + 1 positions (`distance`), which meets the Singleton bound.
-- Over a field any distinct points are unit-separated.
-- Reference: I. S. Reed, G. Solomon, "Polynomial codes over certain finite
-- fields", J. SIAM 8 (1960), 300–304; MacWilliams–Sloane, Ch. 10 §1.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
module Codes.ReedSolomonDistance {c ℓ} (R : CommutativeRing c ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R)) where

open CommutativeRing R
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; length; filter)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Data.Nat.Base as ℕ using (ℕ; _≤_; _∸_)
import Data.Nat.Properties as ℕP
open import Relation.Nullary using (¬_)
open import Polynomial.DenseLaws R using (Poly; eval; addP; negP; add-eval; neg-eval; subtract-equal)
open import Polynomial.Roots R using (Zero)
open import Algebra.UnitSeparatedRoots R using (UnitSeparated; roots-bound)

-- The points where p and q agree.
agreements : ∀ {d} → Poly d → Poly d → List Carrier → List Carrier
agreements p q = filter (λ x → eval p x ≈? eval q x)

agreement-bound : ∀ {d} (p q : Poly d) → ¬ Zero (addP p (negP q)) →
  ∀ xs → UnitSeparated xs → length (agreements p q xs) ≤ d
agreement-bound p q differ xs sep =
  roots-bound (addP p (negP q)) differ (agreements p q xs)
    (AllPairsP.filter⁺ (λ x → eval p x ≈? eval q x) sep)
    (All-map root (AllP.all-filter (λ x → eval p x ≈? eval q x) xs))
  where
  root : ∀ {x} → eval p x ≈ eval q x → eval (addP p (negP q)) x ≈ 0#
  root {x} e = trans (add-eval p (negP q) x) (trans (+-congˡ (neg-eval q x)) (subtract-equal _ _ e))
  All-map = Data.List.Relation.Unary.All.map
    where import Data.List.Relation.Unary.All

-- The codewords differ in at least n − d positions.
distance : ∀ {d} (p q : Poly d) → ¬ Zero (addP p (negP q)) →
  ∀ xs → UnitSeparated xs → length xs ∸ d ≤ length xs ∸ length (agreements p q xs)
distance p q differ xs sep = ℕP.∸-monoʳ-≤ (length xs) (agreement-bound p q differ xs sep)
