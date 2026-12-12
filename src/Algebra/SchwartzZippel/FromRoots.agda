{-# OPTIONS --safe --without-K #-}
-- Schwartz–Zippel from a univariate root bound.
--
-- Let Sep be a relation on points and suppose every polynomial p of degree
-- ≤ d that is not the zero polynomial has at most d roots in any list of
-- pairwise Sep-related points (`bound`). Then, for such a list S of s
-- points and a nonzero f with degree ≤ d in each of k variables,
--     s · #{x ∈ Sᵏ : f(x) = 0} ≤ k·d·sᵏ                     (`schwartz-zippel`).
-- Instances: Sep = distinctness over a domain (`Algebra.SchwartzZippel`),
-- Sep = unit difference over any commutative ring
-- (`Algebra.UnitSeparatedRoots`).
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.Core using (Rel)
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Nat.Base using (_≤_)
open import Data.Empty using (⊥)
import Polynomial.DenseLaws
import Polynomial.Roots
module Algebra.SchwartzZippel.FromRoots {c ℓ r} (R : CommutativeRing c ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (Sep : Rel (CommutativeRing.Carrier R) r)
  (bound : ∀ {d} (p : Polynomial.DenseLaws.Poly R d) → (Polynomial.Roots.Zero R p → ⊥) →
     (xs : List (CommutativeRing.Carrier R)) → AllPairs Sep xs →
     All (λ x → CommutativeRing._≈_ R (Polynomial.DenseLaws.eval R p x) (CommutativeRing.0# R)) xs → length xs ≤ d) where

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
open import Polynomial.Roots R using (Zero)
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
  (S : List Carrier) → AllPairs Sep S → zeros (V.eval v) S ≤ d
univariate v nonzero S distinct = P.subst (_≤ _) (filter-length (V.eval v) S)
  (bound (fromVec v) (λ z → nonzero (zero-all v z)) (List.filter (root? (V.eval v)) S)
    (AP.filter⁺ (root? (V.eval v)) distinct)
    (LAll.map (λ {x} r → trans (sym (same x)) r) (AllP.all-filter (root? (V.eval v)) S)))
  where
  same : ∀ x → V.eval v x ≈ eval (fromVec v) x
  same x = trans (reflexive (P.cong (λ w → V.eval w x) (P.sym (to-from v)))) (eval-toVec (fromVec v) x)


open Lift (_≈ 0#) (_≈? 0#) public using (IsZero; isZero?)

schwartz-zippel : ∀ k {d} (f : MPoly k d) → ¬ IsZero f → (S : List Carrier) → AllPairs Sep S →
  length S ℕ.* zeros (evalM f) (grid S k) ≤ k ℕ.* d ℕ.* length S ^ k
schwartz-zippel k f nz S sep = Lift.lifted (_≈ 0#) (_≈? 0#) S (λ v nz′ → univariate v nz′ S sep) k f nz

-- A nonzero f of individual degree < |S| has a point of Sᵏ where it is
-- nonzero; equivalently, f vanishing on all of Sᵏ is the zero polynomial.
open import Data.List.Membership.Propositional using (_∈_)

nonzero-point : ∀ k {d} (f : MPoly k d) → ¬ IsZero f → (S : List Carrier) → AllPairs Sep S → d ℕ.< length S →
  Σ (Vec Carrier k) λ xs → VAll.All (_∈ S) xs × ¬ (evalM f xs ≈ 0#)
nonzero-point k f nz S sep d<s = Lift.nonvanishing (_≈ 0#) (_≈? 0#) S (λ v nz′ → univariate v nz′ S sep) k f d<s nz

