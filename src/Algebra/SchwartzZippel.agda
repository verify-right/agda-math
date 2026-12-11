{-# OPTIONS --safe --without-K #-}
-- The Schwartz–Zippel lemma on grids, constructively.
--
-- Over a commutative ring with decidable equality and no zero divisors,
-- let S be a list of s pairwise distinct points.
--   * Univariate: a nonzero coefficient vector of degree ≤ d vanishes at no
--     more than d points of S                       (`univariate`).
--   * Multivariate: a polynomial in k variables with degree ≤ d in each
--     variable (`MPoly k d`, nested coefficient vectors) that is not the
--     zero polynomial vanishes on at most k·d·s^(k−1) points of Sᵏ, stated
--     without subtraction as
--         s · #{x ∈ Sᵏ : f(x) = 0} ≤ k · d · sᵏ        (`schwartz-zippel`),
--     i.e. Pr_{x ← Sᵏ}[f(x) = 0] ≤ k·d/s.
-- Proof of the step: write f = Σᵢ gᵢ(xs)·xⁱ and fix a nonzero coefficient g.
-- For each xs, the univariate slice has ≤ d zeros unless all its
-- coefficients vanish, which forces g(xs) = 0; so the zeros over x number
-- at most d + s·[g(xs) = 0]. Sum over xs and apply induction to g.
-- The induction (`Algebra.SchwartzZippel.Grid.Lift.lifted`) needs only a decidable predicate N
-- ("f vanishes") and a univariate bound for N on S; the domain instance takes
-- N = (_≈ 0#). `Algebra.GaloisSchwartzZippel` takes N(a) = (φ a ≈ 0).
-- References: Schwartz, J. ACM 27 (1980) Lemma 1; Zippel, EUROSAM 1979;
-- this is the grid (per-variable degree) form. Reuses
-- `Polynomial.Roots.IntegralDomain.roots-bound` and the list totals of
-- `Probability.Finite` (restated at any level).
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
module Algebra.SchwartzZippel {c ℓ} (R : CommutativeRing c ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.0# R) →
     CommutativeRing._≈_ R a (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R b (CommutativeRing.0# R)) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s; _^_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base as List using (List; []; _∷_; length; concatMap)
open import Data.List.Relation.Unary.All as LAll using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
open import Data.Vec.Relation.Unary.All as VAll using ([]; _∷_)
open import Relation.Nullary using (¬_; Dec; yes; no; does)
open import Relation.Nullary.Decidable using (_×?_)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Relation.Unary using () renaming (Decidable to Decidable₁)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.DenseLaws R using (Poly; eval; fromVec; toVec; eval-toVec; to-from)
open import Polynomial.Roots R using (Zero; Distinct)
import Polynomial.Roots R as Roots
open Roots.IntegralDomain no-zero-divisors using (roots-bound)
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring R) as V
open import Algebra.SchwartzZippel.Grid R public

-- Number of zeros of g along a list.
zeros : ∀ {a} {A : Set a} → (A → Carrier) → List A → ℕ
zeros g = total (λ a → [ does (g a ≈? 0#) ])

------------------------------------------------------------------------
-- Univariate

private
  import Data.List.Relation.Unary.AllPairs.Properties as AP
  import Data.List.Relation.Unary.All.Properties as AllP

  root? : (g : Carrier → Carrier) → Decidable₁ (λ x → g x ≈ 0#)
  root? g x = g x ≈? 0#

  filter-length : (g : Carrier → Carrier) → ∀ xs → length (List.filter (root? g) xs) ≡ zeros g xs
  filter-length g [] = P.refl
  filter-length g (x ∷ xs) with g x ≈? 0#
  ... | yes _ = P.cong suc (filter-length g xs)
  ... | no _ = filter-length g xs

  -- Zero (fromVec v) forces all of v to vanish.
  zero-all : ∀ {d} (v : Vec Carrier (suc d)) → Zero (fromVec v) → VAll.All (_≈ 0#) v
  zero-all (a ∷ []) z = z ∷ []
  zero-all (a ∷ b ∷ bs) (a0 , z) = a0 ∷ zero-all (b ∷ bs) z

univariate : ∀ {d} (v : Vec Carrier (suc d)) → ¬ VAll.All (_≈ 0#) v →
  (S : List Carrier) → Distinct S → zeros (V.eval v) S ≤ d
univariate v nonzero S distinct = P.subst (_≤ _) (filter-length (V.eval v) S)
  (roots-bound (fromVec v) (λ z → nonzero (zero-all v z)) (List.filter (root? (V.eval v)) S)
    (AP.filter⁺ (root? (V.eval v)) distinct)
    (LAll.map (λ {x} r → trans (sym (same x)) r) (AllP.all-filter (root? (V.eval v)) S)))
  where
  same : ∀ x → V.eval v x ≈ eval (fromVec v) x
  same x = trans (reflexive (P.cong (λ w → V.eval w x) (P.sym (to-from v)))) (eval-toVec (fromVec v) x)

------------------------------------------------------------------------
-- Domain instance: N = (_≈ 0#)

open Lift (_≈ 0#) (_≈? 0#) public using (IsZero; isZero?)

schwartz-zippel : ∀ k {d} (f : MPoly k d) → ¬ IsZero f → (S : List Carrier) → Distinct S →
  length S ℕ.* zeros (evalM f) (grid S k) ≤ k ℕ.* d ℕ.* length S ^ k
schwartz-zippel k f nz S distinct = Lift.lifted (_≈ 0#) (_≈? 0#) S (λ v nz′ → univariate v nz′ S distinct) k f nz
