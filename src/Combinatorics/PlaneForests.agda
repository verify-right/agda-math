{-# OPTIONS --safe --without-K #-}
-- Plane trees and ordered forests: enumerations with exact counts.
--
-- A rooted plane tree with s edges corresponds to a binary tree with s
-- nodes (first child / next sibling). `trees s` lists all binary trees
-- with s nodes, and its length is the Catalan number defined by the
-- first-child recurrence
--   C₀ = 1,   C_{s+1} = Σ_{i ≤ s} Cᵢ·C_{s−i}                  (`trees-count`).
-- An ordered forest of c nontrivial plane trees with t edges in total is a
-- list of c shapes with positive edge counts summing to t; `forests c t`
-- lists them, with length
--   T(0, 0) = 1,  T(0, t+1) = 0,  T(c+1, t) = Σ_{s=1}^{t} C_s·T(c, t − s)
-- (`forests-count`). The recurrence replaces the closed form
-- T(c, t) = (c/t)·C(2t, t − c), which is not needed for certificates.
-- Source: HQC hypergraph-counting note §1 (mixed-shift forest count);
--   R. P. Stanley, Enumerative Combinatorics Vol. 2, §6.2 (plane trees and
--   Catalan numbers).
module Combinatorics.PlaneForests where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; [_]; map; concatMap; concat; length; _++_; upTo)
open import Data.List.Properties using (length-map; length-++)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat.Base using (_≤_; z≤n; s≤s)

-- Binary trees (plane trees by first child / next sibling).
data Bin : Set where
  leaf : Bin
  node : Bin → Bin → Bin

-- Σ_{i ≤ k} f(i).
Σ≤ : ℕ → (ℕ → ℕ) → ℕ
Σ≤ zero f = f 0
Σ≤ (suc k) f = f 0 + Σ≤ k (λ i → f (suc i))

-- Concatenate over i ≤ k.
cat≤ : ∀ {A : Set} → ℕ → (ℕ → List A) → List A
cat≤ zero f = f 0
cat≤ (suc k) f = f 0 ++ cat≤ k (λ i → f (suc i))

length-cat≤ : ∀ {A : Set} k (f : ℕ → List A) → length (cat≤ k f) ≡ Σ≤ k (λ i → length (f i))
length-cat≤ zero f = refl
length-cat≤ (suc k) f = trans (length-++ (f 0)) (cong (length (f 0) +_) (length-cat≤ k (λ i → f (suc i))))

-- All pairs.
pairs : ∀ {A B C : Set} → (A → B → C) → List A → List B → List C
pairs g xs ys = concatMap (λ x → map (g x) ys) xs

length-pairs : ∀ {A B C : Set} (g : A → B → C) xs ys → length (pairs g xs ys) ≡ length xs * length ys
length-pairs g [] ys = refl
length-pairs g (x ∷ xs) ys = trans (length-++ (map (g x) ys)) (cong₂ _+_ (length-map (g x) ys) (length-pairs g xs ys))

------------------------------------------------------------------------
-- Trees with fuel (fuel ≥ size), then without.

tr : ℕ → ℕ → List Bin
tr _ zero = [ leaf ]
tr zero (suc s) = []
tr (suc f) (suc s) = cat≤ s (λ i → pairs node (tr f i) (tr f (s ∸ i)))

cat-fuel : ℕ → ℕ → ℕ
cat-fuel _ zero = 1
cat-fuel zero (suc s) = 0
cat-fuel (suc f) (suc s) = Σ≤ s (λ i → cat-fuel f i * cat-fuel f (s ∸ i))

tr-count : ∀ f s → length (tr f s) ≡ cat-fuel f s
tr-count f zero = refl
tr-count zero (suc s) = refl
tr-count (suc f) (suc s) = trans (length-cat≤ s (λ i → pairs node (tr f i) (tr f (s ∸ i)))) (Σ≤-cong s (λ i _ → trans (length-pairs node (tr f i) (tr f (s ∸ i))) (cong₂ _*_ (tr-count f i) (tr-count f (s ∸ i)))))
  where
  Σ≤-cong : ∀ k {g h : ℕ → ℕ} → (∀ i → i ≤ k → g i ≡ h i) → Σ≤ k g ≡ Σ≤ k h
  Σ≤-cong zero e = e 0 z≤n
  Σ≤-cong (suc k) e = cong₂ _+_ (e 0 z≤n) (Σ≤-cong k (λ i le → e (suc i) (s≤s le)))

-- Trees with s nodes (plane trees with s edges).
trees : ℕ → List Bin
trees s = tr s s

-- Catalan numbers.
C : ℕ → ℕ
C s = cat-fuel s s

trees-count : ∀ s → length (trees s) ≡ C s
trees-count s = tr-count s s

private
  Σ≤-cong : ∀ k {g h : ℕ → ℕ} → (∀ i → i ≤ k → g i ≡ h i) → Σ≤ k g ≡ Σ≤ k h
  Σ≤-cong zero e = e 0 z≤n
  Σ≤-cong (suc k) e = cong₂ _+_ (e 0 z≤n) (Σ≤-cong k (λ i le → e (suc i) (s≤s le)))

-- Enough fuel gives the same count.
fuel-indep : ∀ f g s → s ≤ f → s ≤ g → cat-fuel f s ≡ cat-fuel g s
fuel-indep f g zero _ _ = refl
fuel-indep (suc f) (suc g) (suc s) (s≤s sf) (s≤s sg) = Σ≤-cong s (λ i i≤s → cong₂ _*_
  (fuel-indep f g i (NP.≤-trans i≤s sf) (NP.≤-trans i≤s sg))
  (fuel-indep f g (s ∸ i) (NP.≤-trans (NP.m∸n≤m s i) sf) (NP.≤-trans (NP.m∸n≤m s i) sg)))

-- C_{s+1} = Σ_{i ≤ s} Cᵢ·C_{s−i}.
catalan-rec : ∀ s → C (suc s) ≡ Σ≤ s (λ i → C i * C (s ∸ i))
catalan-rec s = Σ≤-cong s (λ i i≤s → cong₂ _*_ (fuel-indep s i i i≤s NP.≤-refl) (fuel-indep s (s ∸ i) (s ∸ i) (NP.m∸n≤m s i) NP.≤-refl))

------------------------------------------------------------------------
-- Ordered forests of c nontrivial trees with t edges.

forests : ℕ → ℕ → List (List Bin)
forests zero zero = [ [] ]
forests zero (suc t) = []
forests (suc c) zero = []
forests (suc c) (suc t) = cat≤ t (λ i → pairs _∷_ (trees (suc i)) (forests c (t ∸ i)))

T : ℕ → ℕ → ℕ
T zero zero = 1
T zero (suc t) = 0
T (suc c) zero = 0
T (suc c) (suc t) = Σ≤ t (λ i → C (suc i) * T c (t ∸ i))

forests-count : ∀ c t → length (forests c t) ≡ T c t
forests-count zero zero = refl
forests-count zero (suc t) = refl
forests-count (suc c) zero = refl
forests-count (suc c) (suc t) = trans (length-cat≤ t (λ i → pairs _∷_ (trees (suc i)) (forests c (t ∸ i))))
  (Σ≤-cong t (λ i _ → trans (length-pairs _∷_ (trees (suc i)) (forests c (t ∸ i))) (cong₂ _*_ (trees-count (suc i)) (forests-count c (t ∸ i)))))

------------------------------------------------------------------------
-- The enumeration lists exactly the trees of each size.

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.Any.Properties as AnyP
import Data.List.Relation.Unary.All.Properties as AllP

size : Bin → ℕ
size leaf = 0
size (node l r) = suc (size l + size r)

private
  ∈-cat≤ : ∀ {A : Set} k (f : ℕ → List A) i {x} → i ≤ k → x ∈ f i → x ∈ cat≤ k f
  ∈-cat≤ zero f .zero z≤n m = m
  ∈-cat≤ (suc k) f zero _ m = AnyP.++⁺ˡ m
  ∈-cat≤ (suc k) f (suc i) (s≤s le) m = AnyP.++⁺ʳ (f 0) (∈-cat≤ k (λ j → f (suc j)) i le m)

  ∈-pairs : ∀ {A B D : Set} (g : A → B → D) {x y} xs ys → x ∈ xs → y ∈ ys → g x y ∈ pairs g xs ys
  ∈-pairs g (x ∷ xs) ys (here refl) my = AnyP.++⁺ˡ (AnyP.map⁺ (Data.List.Relation.Unary.Any.map (cong (g x)) my))
    where import Data.List.Relation.Unary.Any
  ∈-pairs g (x′ ∷ xs) ys (there mx) my = AnyP.++⁺ʳ (map (g x′) ys) (∈-pairs g xs ys mx my)

  All-cat≤ : ∀ {A : Set} {P : A → Set} k (f : ℕ → List A) → (∀ i → i ≤ k → All P (f i)) → All P (cat≤ k f)
  All-cat≤ zero f h = h 0 z≤n
  All-cat≤ (suc k) f h = AllP.++⁺ (h 0 z≤n) (All-cat≤ k (λ i → f (suc i)) (λ i le → h (suc i) (s≤s le)))

  All-pairs : ∀ {A B D : Set} {P : D → Set} (g : A → B → D) xs ys → (∀ x y → x ∈ xs → y ∈ ys → P (g x y)) → All P (pairs g xs ys)
  All-pairs g [] ys h = []
  All-pairs g (x ∷ xs) ys h = AllP.++⁺ (AllP.map⁺ (all-ys ys (λ y m → h x y (here refl) m))) (All-pairs g xs ys (λ x′ y mx my → h x′ y (there mx) my))
    where
    all-ys : ∀ zs → (∀ y → y ∈ zs → _) → All _ zs
    all-ys [] _ = []
    all-ys (z ∷ zs) k = k z (here refl) ∷ all-ys zs (λ y m → k y (there m))

-- Every tree with s nodes is listed (fuel ≥ s).
tr-complete : ∀ f b → size b ≤ f → b ∈ tr f (size b)
tr-complete f leaf _ = here refl
tr-complete (suc f) (node l r) (s≤s le) = ∈-cat≤ (size l + size r) (λ i → pairs node (tr f i) (tr f ((size l + size r) ∸ i))) (size l) (NP.m≤m+n _ _)
  (subst (λ k → node l r ∈ pairs node (tr f (size l)) (tr f k)) (sym (NP.m+n∸m≡n (size l) (size r)))
    (∈-pairs node (tr f (size l)) (tr f (size r)) (tr-complete f l (NP.≤-trans (NP.m≤m+n _ _) le)) (tr-complete f r (NP.≤-trans (NP.m≤n+m _ _) le))))

trees-complete : ∀ b → b ∈ trees (size b)
trees-complete b = tr-complete (size b) b NP.≤-refl

-- Every listed tree has the right size.
tr-sound : ∀ f s → All (λ b → size b ≡ s) (tr f s)
tr-sound f zero = refl ∷ []
tr-sound zero (suc s) = []
tr-sound (suc f) (suc s) = All-cat≤ s (λ i → pairs node (tr f i) (tr f (s ∸ i))) (λ i i≤s → All-pairs node (tr f i) (tr f (s ∸ i))
  (λ l r ml mr → cong suc (trans (cong₂ _+_ (Data.List.Relation.Unary.All.lookup (tr-sound f i) ml) (Data.List.Relation.Unary.All.lookup (tr-sound f (s ∸ i)) mr)) (NP.m+[n∸m]≡n i≤s))))
  where import Data.List.Relation.Unary.All

trees-sound : ∀ s → All (λ b → size b ≡ s) (trees s)
trees-sound s = tr-sound s s
