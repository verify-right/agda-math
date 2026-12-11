{-# OPTIONS --safe --without-K #-}
-- Schwartz–Zippel through a homomorphism into a domain.
--
-- Let φ : S → D preserve +, · and 0, where D has decidable equality and no
-- zero divisors. Let P be a list of s points of S with pairwise distinct
-- images φ(p). For f ∈ S[x₁, …, x_k] of degree ≤ d in each variable whose
-- reduction φ(f) is nonzero (some coefficient c has φ(c) ≠ 0),
--     s · #{x ∈ Pᵏ : φ(f(x)) = 0} ≤ k·d·sᵏ                (`schwartz-zippel`).
-- Every exact zero f(x) = 0 is counted, so the bound covers them too.
-- Main instance: S = GR(p^e, r) (e.g. ℤ/p^e), D its residue field, P a set
-- whose pairwise differences are units. This is the soundness bound for
-- sumcheck-style protocols over Galois rings; S need not be a domain.
-- Proof: `Algebra.SchwartzZippel.Grid.Lift` with N(a) = (φ a ≈ 0); the
-- univariate bound is `Algebra.ReductionRootBound.residual-roots-bound`.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
open import Data.Sum.Base using (_⊎_)
module Algebra.GaloisSchwartzZippel {c₁ ℓ₁ c₂ ℓ₂} (S : CommutativeRing c₁ ℓ₁) (D : CommutativeRing c₂ ℓ₂)
  (_≟_ : Decidable (CommutativeRing._≈_ D))
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ D (CommutativeRing._*_ D a b) (CommutativeRing.0# D) →
     CommutativeRing._≈_ D a (CommutativeRing.0# D) ⊎ CommutativeRing._≈_ D b (CommutativeRing.0# D))
  (φ : CommutativeRing.Carrier S → CommutativeRing.Carrier D)
  (φ-cong : ∀ {a b} → CommutativeRing._≈_ S a b → CommutativeRing._≈_ D (φ a) (φ b))
  (φ-+ : ∀ a b → CommutativeRing._≈_ D (φ (CommutativeRing._+_ S a b)) (CommutativeRing._+_ D (φ a) (φ b)))
  (φ-* : ∀ a b → CommutativeRing._≈_ D (φ (CommutativeRing._*_ S a b)) (CommutativeRing._*_ D (φ a) (φ b)))
  (φ-0 : CommutativeRing._≈_ D (φ (CommutativeRing.0# S)) (CommutativeRing.0# D)) where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _^_)
open import Data.Nat.Properties as ℕP using (≤-trans; *-monoʳ-≤)
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (_,_)
open import Data.List.Base as List using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All as LAll using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as AP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All as VAll using ([]; _∷_)
open import Relation.Nullary using (¬_; yes; no; does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
module S = CommutativeRing S
module D = CommutativeRing D
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring S) as V
import Polynomial.DenseLaws S as LS
import Polynomial.Roots D as RD
import Algebra.ReductionRootBound S D as RRB
open import Algebra.SchwartzZippel.Grid S public using (MPoly; const; poly; evalM; grid; total; [_])
import Algebra.SchwartzZippel.Grid S as Grid

-- φ(a) = 0: a lies in the kernel of φ.
N : S.Carrier → Set ℓ₂
N a = φ a D.≈ D.0#

open Grid.Lift N (λ a → φ a ≟ D.0#) public using (IsZero; isZero?; nulls)

private
  mapP = RRB.mapP φ φ-cong φ-+ φ-* φ-0

  filter-length : (g : S.Carrier → S.Carrier) → ∀ xs →
    length (List.filter (λ x → φ (g x) ≟ D.0#) xs) ≡ nulls g xs
  filter-length g [] = P.refl
  filter-length g (x ∷ xs) with φ (g x) ≟ D.0#
  ... | yes _ = P.cong suc (filter-length g xs)
  ... | no _ = filter-length g xs

  -- φ(fromVec v) = 0 coefficientwise forces every coefficient into ker φ.
  kernel : ∀ {d} (v : Vec S.Carrier (suc d)) → RD.Zero (mapP (LS.fromVec v)) → VAll.All N v
  kernel (a ∷ []) z = z ∷ []
  kernel (a ∷ b ∷ bs) (a0 , z) = a0 ∷ kernel (b ∷ bs) z

-- The univariate bound: at most d points of P are roots of v modulo ker φ.
univariate : (pts : List S.Carrier) → RD.Distinct (map φ pts) →
  ∀ {d} (v : Vec S.Carrier (suc d)) → ¬ VAll.All N v → nulls (V.eval v) pts ≤ d
univariate pts distinct v nonzero = P.subst (_≤ _) (filter-length (V.eval v) pts)
  (RRB.residual-roots-bound φ φ-cong φ-+ φ-* φ-0 no-zero-divisors (LS.fromVec v)
    (λ z → nonzero (kernel v z)) Q
    (AP.map⁺ (AP.filter⁺ root? (AP.map⁻ distinct)))
    (LAll.map (λ r → D.trans (φ-cong (S.sym (same _))) r) (AllP.all-filter root? pts)))
  where
  root? = λ x → φ (V.eval v x) ≟ D.0#
  Q = List.filter root? pts
  same : ∀ x → V.eval v x S.≈ LS.eval (LS.fromVec v) x
  same x = S.trans (S.reflexive (P.cong (λ w → V.eval w x) (P.sym (LS.to-from v)))) (LS.eval-toVec (LS.fromVec v) x)

schwartz-zippel : ∀ k {d} (f : MPoly k d) → ¬ IsZero f → (pts : List S.Carrier) → RD.Distinct (map φ pts) →
  length pts ℕ.* nulls (evalM f) (grid pts k) ≤ k ℕ.* d ℕ.* length pts ^ k
schwartz-zippel k f nz pts distinct = Grid.Lift.lifted N (λ a → φ a ≟ D.0#) pts (univariate pts distinct) k f nz
