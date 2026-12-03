{-# OPTIONS --safe --without-K #-}
-- Multiplication matrices commute with a change of coefficient ring:
-- for a ring homomorphism f, matrix (map f b) = f ∘ matrix b entrywise,
-- and the same holds for matrix-vector products.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Negacyclic.Change {c₁ ℓ₁ c₂ ℓ₂} (R : CommutativeRing c₁ ℓ₁) (S : CommutativeRing c₂ ℓ₂)
  (nfR : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nfR-correct : ∀ x → CommutativeRing._≈_ R (nfR x) x)
  (nfS : CommutativeRing.Carrier S → CommutativeRing.Carrier S)
  (nfS-correct : ∀ x → CommutativeRing._≈_ S (nfS x) x)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup)
open import Data.Vec.Properties using (lookup-map)
import Relation.Binary.PropositionalEquality as E
open import Data.Bool.Base using (_∧_)
open import Data.Nat.Base using (_<ᵇ_; _∸_)
import Negacyclic.Matrix
import Polynomial.Negacyclic
import Algebra.Properties.Monoid.Sum as Sum
private
  module R = CommutativeRing R
  module S = CommutativeRing S
  module H = IsRingHomomorphism hom
  module MR = Negacyclic.Matrix R nfR nfR-correct
  module MS = Negacyclic.Matrix S nfS nfS-correct
  module PR = Polynomial.Negacyclic R nfR nfR-correct
  module PS = Polynomial.Negacyclic S nfS nfS-correct
  module ΣS = Sum S.+-monoid

at-map : ∀ {n} (b : Vec R.Carrier n) k → PS.at (map f b) k S.≈ f (PR.at b k)
at-map [] k = S.sym H.0#-homo
at-map (x ∷ xs) zero = S.refl
at-map (x ∷ xs) (suc k) = at-map xs k

-- The guard of `entry` depends only on the indices.
entry-map : ∀ {n} (b : Vec R.Carrier n) k (j : Fin n) → MS.entry (map f b) k j S.≈ f (MR.entry b k j)
entry-map {n} b k j with (toℕ j <ᵇ suc k) ∧ (k ∸ toℕ j <ᵇ n)
... | true = at-map b _
... | false = S.sym H.0#-homo

matrix-map : ∀ {n} (b : Vec R.Carrier n) (i j : Fin n) → MS.matrix (map f b) i j S.≈ f (MR.matrix b i j)
matrix-map {n} b i j = S.trans (S.+-cong (entry-map b _ j) (S.-‿cong (entry-map b _ j)))
  (S.trans (S.+-cong S.refl (S.sym (H.-‿homo _))) (S.sym (H.+-homo _ _)))

apply-map : ∀ {n} (b a : Vec R.Carrier n) (i : Fin n) →
  MS.apply (MS.matrix (map f b)) (map f a) i S.≈ f (MR.apply (MR.matrix b) a i)
apply-map {n} b a i = S.trans (ΣS.sum-cong-≋ {n} (λ j → S.*-cong (lookup-map≈ j) (matrix-map b i j)))
  (S.trans (ΣS.sum-cong-≋ {n} (λ j → S.sym (H.*-homo _ _))) (S.sym (sum-homo n _)))
  where
  lookup-map≈ : ∀ j → lookup (map f a) j S.≈ f (lookup a j)
  lookup-map≈ j = S.reflexive (lookup-map j f a)
  sum-homo : ∀ m (g : Fin m → R.Carrier) → f (Sum.sum R.+-monoid g) S.≈ ΣS.sum (λ j → f (g j))
  sum-homo zero g = H.0#-homo
  sum-homo (suc m) g = S.trans (H.+-homo _ _) (S.+-cong S.refl (sum-homo m _))
