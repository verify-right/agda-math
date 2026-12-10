{-# OPTIONS --safe --without-K #-}
-- N = 17 reduced mod m = 5 (q = 3, r = 2, t = 3): residues 0, 1 have 4
-- preimages and residues 2, 3, 4 have 3. Hence TV = rt/(mN) = 6/85 and
-- Σp² = 1/5 + 6/(5·17²).
module NumberTheory.BalancedResidueExample where

open import Data.Bool.Base using (_∨_; if_then_else_)
open import Data.Nat.Base using (ℕ; _≡ᵇ_; _*_; _+_; ∣_-_∣)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary.Decidable using (from-yes)
open import NumberTheory.KernelCount using (count; total)
open import NumberTheory.BalancedResidue

residue-1 : count 17 (P 5 1) ≡ 3 + 1
residue-1 = fibre 5 3 2 1 (from-yes (2 ℕP.≤? 5)) (from-yes (1 ℕP.<? 5))

residue-3 : count 17 (P 5 3) ≡ 3
residue-3 = refl

module L = Laws 3 2 3

l1-distance : total 5 (λ j → ∣ 5 * L.c j - 17 ∣) ≡ 12
l1-distance = L.deviation

collision : 5 * total 5 (λ j → L.c j * L.c j) ≡ 17 * 17 + 6
collision = L.collision

-- Odd residues {1, 3} receive 3·2 + 1 = 7 of the 17 inputs.
odd : total 5 (λ j → if ((j ≡ᵇ 1) ∨ (j ≡ᵇ 3)) then L.c j else 0) ≡ 7
odd = trans (L.event (λ j → (j ≡ᵇ 1) ∨ (j ≡ᵇ 3))) refl

-- Rejection sampling with m = 4, accepting x < 3·4: residue 2 has 3 preimages.
accepted-example : count (3 * 4) (P 4 2) ≡ 3
accepted-example = accepted 4 3 2 (ℕP.m<n⇒m<1+n (ℕP.n<1+n 2))
