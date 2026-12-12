{-# OPTIONS --safe --without-K #-}
-- Root bounds on unit-separated sets, over any commutative ring.
--
-- Call x₁, …, x_m unit-separated if every difference xⱼ − xᵢ (i ≠ j) is a
-- unit. A polynomial p of degree ≤ d that is not the zero polynomial has
-- at most d roots among unit-separated points (`roots-bound`).
-- Proof: as over a domain (`Polynomial.Roots.IntegralDomain`): at a root r,
-- p(x) = (x − r)·q(x); at another root x, multiplying by (x − r)⁻¹ gives
-- q(x) = 0; induct on q. The only change is cancelling a unit instead of
-- using the absence of zero divisors.
-- Consequence (`Algebra.SchwartzZippel.Grid` with N = (_≈ 0#)): Schwartz–Zippel
-- on grids of unit-separated points for every nonzero f (`schwartz-zippel`).
-- In a Galois ring GR(pᵉ, r), points with distinct residues are
-- unit-separated. This bound needs only f ≠ 0, whereas
-- `Algebra.GaloisSchwartzZippel` needs φ(f) ≠ 0 but counts zeros modulo p.
-- The hypothesis is necessary: p·X over ℤ/p² has the p roots 0, p, …,
-- (p − 1)p, whose differences are not units.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.UnitSeparatedRoots {c ℓ} (R : CommutativeRing c ℓ) where

import Data.Nat.Base
import Level
import Relation.Binary.Definitions

open CommutativeRing R
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _,_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.DenseLaws R using (Poly; eval; con; _▹_; quotient)
open import Polynomial.Roots R using (Zero; quotient-zero; factor-at-root)

-- y − x is a unit.
Separated : Carrier → Carrier → Set (c Level.⊔ ℓ)
Separated x y = Σ Carrier λ u → (y - x) * u ≈ 1#

UnitSeparated : List Carrier → Set _
UnitSeparated = AllPairs Separated

-- Another root of p is a root of the quotient by x − r.
root-transfer : ∀ {n} (p : Poly (Data.Nat.Base.suc n)) r x → eval p r ≈ 0# → Separated r x →
  eval p x ≈ 0# → eval (quotient p r) x ≈ 0#
root-transfer p r x hr (u , inv) hx = begin
  g ≈⟨ sym (*-identityˡ g) ⟩
  1# * g ≈⟨ *-cong (sym inv) refl ⟩
  ((x - r) * u) * g ≈⟨ *-cong (*-comm (x - r) u) refl ⟩
  (u * (x - r)) * g ≈⟨ *-assoc u (x - r) g ⟩
  u * ((x - r) * g) ≈⟨ *-cong refl (trans (sym (factor-at-root p r x hr)) hx) ⟩
  u * 0# ≈⟨ zeroʳ u ⟩
  0# ∎
  where g = eval (quotient p r) x
        import Data.Nat.Base

roots-bound : ∀ {d} (p : Poly d) → (Zero p → ⊥) → (xs : List Carrier) → UnitSeparated xs →
  All (λ x → eval p x ≈ 0#) xs → length xs ≤ d
roots-bound p nonzero [] _ _ = z≤n
roots-bound (con a) nonzero (r ∷ xs) _ (root ∷ _) with () ← nonzero root
roots-bound (a ▹ p) nonzero (r ∷ xs) (fresh ∷ separated) (root ∷ roots) =
  s≤s (roots-bound (quotient (a ▹ p) r) (λ q0 → nonzero (quotient-zero (a ▹ p) r root q0)) xs separated
    (All.zipWith (λ (sep , hx) → root-transfer (a ▹ p) r _ root sep hx) (fresh , roots)))

-- Schwartz–Zippel on unit-separated grids (needs decidable equality).
module SchwartzZippel (_≈?_ : Relation.Binary.Definitions.Decidable _≈_) where
  open import Algebra.SchwartzZippel.FromRoots R _≈?_ Separated roots-bound public
