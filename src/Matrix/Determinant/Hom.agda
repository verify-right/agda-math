{-# OPTIONS --safe --without-K #-}
-- Determinants commute with ring homomorphisms: f(det A) = det(f ∘ A).
--
-- D is a polynomial in the entries with integer coefficients ±1 (the
-- signs ε), so a map preserving 0, 1, −, + and · preserves it. The proof
-- maps each layer in turn: signs (`sgn-hom`, `ε-hom`), products of entries
-- (`term-hom`), and finite sums (`sum-hom`, `box-hom`).
-- Uses: reducing an integer determinant modulo n, or embedding it in ℚ.
-- Related: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean, `RingHom.map_det`.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Matrix.Determinant.Hom {a b ℓa ℓb} (R : CommutativeRing a ℓa) (S : CommutativeRing b ℓb)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (<-cmp)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
module R = CommutativeRing R
open CommutativeRing S
open IsRingHomomorphism hom
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid as RS
module DR = Data.Vec.Base
import Matrix.Determinant.Sign R as SR
import Matrix.Determinant.Sign S as SS
import Matrix.Determinant R as DetR
import Matrix.Determinant S as DetS

private
  variable m : ℕ

sum-hom : ∀ {n} (g : Fin n → R.Carrier) → f (RS.sum g) ≈ sum (λ i → f (g i))
sum-hom {zero} g = 0#-homo
sum-hom {suc n} g = trans (+-homo _ _) (+-congˡ (sum-hom (λ i → g (fsuc i))))

box-hom : ∀ {d} (F : Vec (Fin m) d → R.Carrier) → f (DetR.box F) ≈ DetS.box (λ σ → f (F σ))
box-hom {d = zero} F = refl
box-hom {m = m} {d = suc d} F = trans (sum-hom {m} (λ a → DetR.box (λ v → F (a ∷ v)))) (sum-cong-≋ {m} (λ a → box-hom (λ σ → F (a ∷ σ))))

-- −1 ↦ −1.
private
  neg-one : f (R.- R.1#) ≈ - 1#
  neg-one = trans (-‿homo R.1#) (-‿cong 1#-homo)

sgn-hom : (x y : Fin m) → f (SR.sgn x y) ≈ SS.sgn x y
sgn-hom x y with <-cmp x y
... | tri< _ _ _ = 1#-homo
... | tri≈ _ _ _ = 0#-homo
... | tri> _ _ _ = neg-one

Pr-hom : ∀ {d} (x : Fin m) (v : Vec (Fin m) d) → f (SR.Pr x v) ≈ SS.Pr x v
Pr-hom x [] = 1#-homo
Pr-hom x (y ∷ v) = trans (*-homo _ _) (*-cong (sgn-hom x y) (Pr-hom x v))

ε-hom : ∀ {d} (v : Vec (Fin m) d) → f (SR.ε v) ≈ SS.ε v
ε-hom [] = 1#-homo
ε-hom (x ∷ v) = trans (*-homo _ _) (*-cong (Pr-hom x v) (ε-hom v))

term-hom : ∀ {d} (rs : Vec (DetR.Row m) d) σ → f (DetR.term rs σ) ≈ DetS.term (map (λ r j → f (r j)) rs) σ
term-hom [] [] = 1#-homo
term-hom (r ∷ rs) (x ∷ σ) = trans (*-homo _ _) (*-congˡ (term-hom rs σ))

D-hom : ∀ {d} (rs : Vec (DetR.Row m) d) → f (DetR.D rs) ≈ DetS.D (map (λ r j → f (r j)) rs)
D-hom {m = m} {d = d} rs = trans (box-hom {m = m} {d = d} (λ σ → SR.ε σ R.* DetR.term rs σ)) (DetS.box-cong {d = d} (λ σ → trans (*-homo _ _) (*-cong (ε-hom σ) (term-hom rs σ))))

det-hom : ∀ {n} (A : Fin n → DetR.Row n) → f (DetR.det A) ≈ DetS.det (λ i j → f (A i j))
det-hom A = trans (D-hom (tabulate A)) (reflexive (P.cong DetS.D (P.sym (tabulate-∘ (λ r j → f (r j)) A))))
  where
  import Relation.Binary.PropositionalEquality as P
  open import Data.Vec.Properties using (tabulate-∘)
