{-# OPTIONS --safe --without-K #-}
-- Root bound for unit-separated nodes over any commutative ring.
--
-- Nodes x₁, …, x_m are unit-separated if xⱼ − xᵢ is a unit for all i < j,
-- with an explicit inverse as witness (`UnitSeparated`). A nonzero
-- polynomial (some coefficient is nonzero) of degree ≤ d over a commutative
-- ring R has at most d roots among unit-separated nodes (`roots-bound`).
-- R need not be a domain and no map to a residue field is used.
-- Proof: as for domains, divide by the monic X − r at a root r
-- (`Polynomial.Dense.quotient`). Another root x of p is a root of the
-- quotient q, because (x − r)·q(x) = p(x) = 0 and x − r is invertible; a
-- zero quotient would make p zero (`Polynomial.Roots.quotient-zero`).
-- Compared with `Algebra.ReductionRootBound` (a homomorphism to a domain,
-- nonzero image φ(f)), this needs only f ≠ 0, so it also covers
-- f ≡ 0 modulo the residue characteristic, e.g. 2X(X − 1) over ℤ/4.
-- Without unit differences the bound fails: 2X has the roots 0 and 2 over
-- ℤ/4 and X² − 1 has the four roots 1, 3, 5, 7 over ℤ/8
-- (`Algebra.UnitRootsExample`).
-- Reference: R. Lidl, H. Niederreiter, Finite Fields, 2nd ed., Cambridge
--   University Press, 1997, Theorem 1.66 (roots of polynomials over
--   domains); the unit-separated form is an independent adaptation.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.UnitRoots {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Polynomial.DenseLaws R using (Poly; eval; quotient; division)
open import Polynomial.Roots R using (Zero; quotient-zero; factor-at-root)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid

-- x − r is invertible, with the inverse as data.
UnitDiff : Carrier → Carrier → Set _
UnitDiff r x = Σ Carrier λ u → (x - r) * u ≈ 1#

UnitSeparated : List Carrier → Set _
UnitSeparated = AllPairs UnitDiff

-- A root of p other than r, unit-separated from r, is a root of the quotient.
root-transfer : ∀ {n} (p : Poly (suc n)) r x → eval p r ≈ 0# → UnitDiff r x → eval p x ≈ 0# → eval (quotient p r) x ≈ 0#
root-transfer p r x hr (u , inv) hx = begin
  eval (quotient p r) x               ≈⟨ sym (*-identityˡ _) ⟩
  1# * eval (quotient p r) x          ≈⟨ *-congʳ (sym inv) ⟩
  ((x - r) * u) * eval (quotient p r) x ≈⟨ *-congʳ (*-comm _ _) ⟩
  (u * (x - r)) * eval (quotient p r) x ≈⟨ *-assoc _ _ _ ⟩
  u * ((x - r) * eval (quotient p r) x) ≈⟨ *-congˡ (sym (factor-at-root p r x hr)) ⟩
  u * eval p x                        ≈⟨ *-congˡ hx ⟩
  u * 0#                              ≈⟨ zeroʳ u ⟩
  0#                                  ∎

roots-bound : ∀ {d} (p : Poly d) → (Zero p → ⊥) → (xs : List Carrier) → UnitSeparated xs →
  All (λ x → eval p x ≈ 0#) xs → length xs ≤ d
roots-bound p nonzero [] _ _ = z≤n
roots-bound (Poly.con a) nonzero (r ∷ xs) _ (root ∷ _) with () ← nonzero root
roots-bound {suc d} p nonzero (r ∷ xs) (fresh ∷ separated) (root ∷ roots) =
  s≤s (roots-bound (quotient p r) (λ q0 → nonzero (quotient-zero p r root q0)) xs separated
    (All.zipWith (λ (unit , hx) → root-transfer p r _ root unit hx) (fresh , roots)))
