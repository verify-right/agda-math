{-# OPTIONS --safe --without-K #-}
-- ℤ/4 → 𝔽₂ (reduction mod 2).
--   * x² + 3 = x² − 1 has the roots 1 and 3 in ℤ/4, more than one root of
--     x² + 1 over 𝔽₂; they have equal residues, so the bound (which counts
--     roots with distinct residues) is not contradicted.
--   * 2x has the two roots 0, 2 with distinct residues although it has
--     degree 1: its reduction is 0, so the hypothesis φ(f) ≠ 0 is needed.
module Algebra.ReductionRootBoundExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

Z4 F2 : CommutativeRing _ _
Z4 = ring (modular 3) (from-yes (laws? (modular 3)))
F2 = ring (modular 1) (from-yes (laws? (modular 1)))

open import Algebra.ReductionRootBound Z4 F2
import Polynomial.Dense Z4 as P4
import Polynomial.Roots F2 as R2

φ : Fin 4 → Fin 2
φ 0F = 0F
φ 1F = 1F
φ 2F = 0F
φ 3F = 1F

module Z = CommutativeRing Z4
module F = CommutativeRing F2

φ-+ : ∀ a b → φ (a Z.+ b) ≡ φ a F.+ φ b
φ-+ 0F 0F = refl ; φ-+ 0F 1F = refl ; φ-+ 0F 2F = refl ; φ-+ 0F 3F = refl
φ-+ 1F 0F = refl ; φ-+ 1F 1F = refl ; φ-+ 1F 2F = refl ; φ-+ 1F 3F = refl
φ-+ 2F 0F = refl ; φ-+ 2F 1F = refl ; φ-+ 2F 2F = refl ; φ-+ 2F 3F = refl
φ-+ 3F 0F = refl ; φ-+ 3F 1F = refl ; φ-+ 3F 2F = refl ; φ-+ 3F 3F = refl

φ-* : ∀ a b → φ (a Z.* b) ≡ φ a F.* φ b
φ-* 0F 0F = refl ; φ-* 0F 1F = refl ; φ-* 0F 2F = refl ; φ-* 0F 3F = refl
φ-* 1F 0F = refl ; φ-* 1F 1F = refl ; φ-* 1F 2F = refl ; φ-* 1F 3F = refl
φ-* 2F 0F = refl ; φ-* 2F 1F = refl ; φ-* 2F 2F = refl ; φ-* 2F 3F = refl
φ-* 3F 0F = refl ; φ-* 3F 1F = refl ; φ-* 3F 2F = refl ; φ-* 3F 3F = refl

domain : ∀ a b → a F.* b ≡ F.0# → a ≡ F.0# ⊎ b ≡ F.0#
domain 0F _ _ = inj₁ refl
domain 1F 0F _ = inj₂ refl
domain 1F 1F ()

-- x² + 3 over ℤ/4 (coefficients lowest first).
f : P4.Poly 2
f = 3F P4.▹ (0F P4.▹ P4.con 1F)

two-roots : _≡_ {A = Fin 4 × Fin 4} (P4.eval f 1F , P4.eval f 3F) (0F , 0F)
two-roots = refl

-- The theorem for f and the root list [1].
instance-bound = roots-bound φ (λ e → Relation.Binary.PropositionalEquality.cong φ e) φ-+ φ-* refl domain
  f (λ { (() , _) }) (1F ∷ []) ([] ∷ []) (refl ∷ [])
  where import Relation.Binary.PropositionalEquality

-- 2x: two roots with distinct residues, degree 1, zero reduction.
g : P4.Poly 1
g = 0F P4.▹ P4.con 2F

zero-reduction : _≡_ {A = Fin 4 × Fin 4} (P4.eval g 0F , P4.eval g 2F) (0F , 0F)
zero-reduction = refl
