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

-- Finite sums over lists (level-polymorphic).
total : ∀ {a} {A : Set a} → (A → ℕ) → List A → ℕ
total g [] = 0
total g (x ∷ xs) = g x ℕ.+ total g xs

[_] : Bool → ℕ
[ true ] = 1
[ false ] = 0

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
-- Multivariate polynomials with degree ≤ d in each variable

-- f(x, xs) = Σᵢ fᵢ(xs)·xⁱ is stored as its coefficients fᵢ in the
-- remaining variables (an inductive family, so k and d are inferable).
data MPoly : ℕ → ℕ → Set c where
  const : ∀ {d} → Carrier → MPoly zero d
  poly : ∀ {k d} → Vec (MPoly k d) (suc d) → MPoly (suc k) d

evalM : ∀ {k d} → MPoly k d → Vec Carrier k → Carrier
evalM (const a) [] = a
evalM (poly cs) (x ∷ xs) = V.eval (Vec.map (λ g → evalM g xs) cs) x

-- The zero polynomial: every coefficient vanishes.
IsZero : ∀ {k d} → MPoly k d → Set ℓ
AllZero : ∀ {k d n} → Vec (MPoly k d) n → Set ℓ
IsZero (const a) = a ≈ 0#
IsZero (poly cs) = AllZero cs
AllZero [] = ⊤
AllZero (g ∷ cs) = IsZero g × AllZero cs

isZero? : ∀ {k d} (f : MPoly k d) → Dec (IsZero f)
allZero? : ∀ {k d n} (cs : Vec (MPoly k d) n) → Dec (AllZero cs)
isZero? (const a) = a ≈? 0#
isZero? (poly cs) = allZero? cs
allZero? [] = yes tt
allZero? (g ∷ cs) = isZero? g ×? allZero? cs

-- All points of Sᵏ.
grid : List Carrier → ∀ k → List (Vec Carrier k)
grid S zero = [] ∷ []
grid S (suc k) = concatMap (λ xs → List.map (_∷ xs) S) (grid S k)

------------------------------------------------------------------------
-- Finite-sum lemmas

private
  open ℕP using (≤-refl; ≤-trans; +-mono-≤; *-monoʳ-≤; module ≤-Reasoning)
  open import Data.Nat.Tactic.RingSolver using (solve-∀)

  total-++ : ∀ {a} {A : Set a} (g : A → ℕ) xs ys → total g (xs List.++ ys) ≡ total g xs ℕ.+ total g ys
  total-++ g [] ys = P.refl
  total-++ g (x ∷ xs) ys = P.trans (P.cong (g x ℕ.+_) (total-++ g xs ys)) (P.sym (ℕP.+-assoc (g x) _ _))

  total-concatMap : ∀ {a b} {A : Set a} {B : Set b} (g : B → ℕ) (f : A → List B) xs →
    total g (concatMap f xs) ≡ total (λ x → total g (f x)) xs
  total-concatMap g f [] = P.refl
  total-concatMap g f (x ∷ xs) = P.trans (total-++ g (f x) (concatMap f xs)) (P.cong (total g (f x) ℕ.+_) (total-concatMap g f xs))

  total-map : ∀ {a b} {A : Set a} {B : Set b} (g : B → ℕ) (f : A → B) xs → total g (List.map f xs) ≡ total (λ x → g (f x)) xs
  total-map g f [] = P.refl
  total-map g f (x ∷ xs) = P.cong (g (f x) ℕ.+_) (total-map g f xs)

  total-mono : ∀ {a} {A : Set a} {g h : A → ℕ} → (∀ x → g x ≤ h x) → ∀ xs → total g xs ≤ total h xs
  total-mono le [] = z≤n
  total-mono le (x ∷ xs) = +-mono-≤ (le x) (total-mono le xs)

  -- Σ (d + s·hₓ) = d·|xs| + s·Σ h
  total-affine : ∀ {a} {A : Set a} d s (h : A → ℕ) xs → total (λ x → d ℕ.+ s ℕ.* h x) xs ≡ d ℕ.* length xs ℕ.+ s ℕ.* total h xs
  total-affine d s h [] = P.cong₂ ℕ._+_ (P.sym (ℕP.*-zeroʳ d)) (P.sym (ℕP.*-zeroʳ s))
  total-affine d s h (x ∷ xs) = P.trans (P.cong ((d ℕ.+ s ℕ.* h x) ℕ.+_) (total-affine d s h xs))
    (step d s (h x) (length xs) (total h xs))
    where
    step : ∀ d s a n t → (d ℕ.+ s ℕ.* a) ℕ.+ (d ℕ.* n ℕ.+ s ℕ.* t) ≡ d ℕ.* suc n ℕ.+ s ℕ.* (a ℕ.+ t)
    step = solve-∀

  [_]≤1 : ∀ b → [ b ] ≤ 1
  [ true ]≤1 = ≤-refl
  [ false ]≤1 = z≤n

  zeros-≤ : ∀ {a} {A : Set a} (g : A → Carrier) xs → zeros g xs ≤ length xs
  zeros-≤ g [] = z≤n
  zeros-≤ g (x ∷ xs) = +-mono-≤ ([ does (g x ≈? 0#) ]≤1) (zeros-≤ g xs)

  length-grid : ∀ S k → length (grid S k) ≡ length S ^ k
  length-grid S zero = P.refl
  length-grid S (suc k) = P.trans (length-concat (grid S k)) (P.trans (P.cong (length S ℕ.*_) (length-grid S k)) P.refl)
    where
    length-concat : ∀ (G : List (Vec Carrier k)) → length (concatMap (λ xs → List.map (_∷ xs) S) G) ≡ length S ℕ.* length G
    length-concat [] = P.sym (ℕP.*-zeroʳ (length S))
    length-concat (xs ∷ G) = P.trans (Data.List.Properties.length-++ (List.map (_∷ xs) S))
      (P.trans (P.cong₂ ℕ._+_ (Data.List.Properties.length-map (_∷ xs) S) (length-concat G)) (P.sym (ℕP.*-suc (length S) (length G))))
      where import Data.List.Properties

  -- A nonzero coefficient vector has a nonzero entry.
  find : ∀ {k d n} (cs : Vec (MPoly k d) n) → ¬ AllZero cs → Σ (Fin n) λ i → ¬ IsZero (lookup cs i)
  find [] nz = ⊥-elim (nz tt)
  find (g ∷ cs) nz with isZero? g
  ... | no ¬z = F.zero , ¬z
  ... | yes z = let (i , h) = find cs (λ zs → nz (z , zs)) in F.suc i , h

  coefficient : ∀ {k d n} (cs : Vec (MPoly k d) n) xs i →
    VAll.All (_≈ 0#) (Vec.map (λ g → evalM g xs) cs) → evalM (lookup cs i) xs ≈ 0#
  coefficient (g ∷ cs) xs F.zero (z ∷ _) = z
  coefficient (g ∷ cs) xs (F.suc i) (_ ∷ zs) = coefficient cs xs i zs

------------------------------------------------------------------------
-- The bound

schwartz-zippel : ∀ k {d} (f : MPoly k d) → ¬ IsZero f → (S : List Carrier) → Distinct S →
  length S ℕ.* zeros (evalM f) (grid S k) ≤ k ℕ.* d ℕ.* length S ^ k
schwartz-zippel zero (const c) nz S distinct with c ≈? 0#
... | yes z = ⊥-elim (nz z)
... | no _ = ≤-reflexive (ℕP.*-zeroʳ (length S))
  where open ℕP using (≤-reflexive)
schwartz-zippel (suc k) {d} (poly cs) nz S distinct = begin
  s ℕ.* zeros (evalM (poly cs)) (grid S (suc k))
    ≡⟨ P.cong (s ℕ.*_) (P.trans (total-concatMap _ (λ xs → List.map (_∷ xs) S) (grid S k))
         (total-cong (λ xs → total-map _ (_∷ xs) S) (grid S k))) ⟩
  s ℕ.* total (λ xs → zeros (λ x → evalM (poly cs) (x ∷ xs)) S) G
    ≤⟨ *-monoʳ-≤ s (total-mono slice G) ⟩
  s ℕ.* total (λ xs → d ℕ.+ s ℕ.* [ does (evalM g xs ≈? 0#) ]) G
    ≡⟨ P.cong (s ℕ.*_) (P.trans (total-affine d s _ G) (P.cong (λ n → d ℕ.* n ℕ.+ s ℕ.* zeros (evalM g) G) (length-grid S k))) ⟩
  s ℕ.* (d ℕ.* s ^ k ℕ.+ s ℕ.* zeros (evalM g) G)
    ≤⟨ *-monoʳ-≤ s (+-mono-≤ (≤-refl {d ℕ.* s ^ k}) (schwartz-zippel k g nz-g S distinct)) ⟩
  s ℕ.* (d ℕ.* s ^ k ℕ.+ k ℕ.* d ℕ.* s ^ k)
    ≡⟨ arith s d k (s ^ k) ⟩
  suc k ℕ.* d ℕ.* (s ℕ.* s ^ k) ∎
  where
  open ≤-Reasoning
  s = length S
  G = grid S k
  picked = find cs nz
  g : MPoly k d
  g = lookup cs (proj₁ picked)
  nz-g : ¬ IsZero g
  nz-g = proj₂ picked

  total-cong : ∀ {a} {A : Set a} {u v : A → ℕ} → (∀ x → u x ≡ v x) → ∀ xs → total u xs ≡ total v xs
  total-cong e [] = P.refl
  total-cong e (x ∷ xs) = P.cong₂ ℕ._+_ (e x) (total-cong e xs)

  arith : ∀ s d k p → s ℕ.* (d ℕ.* p ℕ.+ k ℕ.* d ℕ.* p) ≡ suc k ℕ.* d ℕ.* (s ℕ.* p)
  arith = solve-∀

  -- Zeros of one slice: ≤ d, or ≤ s when the chosen coefficient vanishes.
  slice′ : ∀ xs (dec : Dec (evalM g xs ≈ 0#)) → zeros (λ x → evalM (poly cs) (x ∷ xs)) S ≤ d ℕ.+ s ℕ.* [ does dec ]
  slice′ xs (yes _) = ≤-trans (zeros-≤ _ S) (≤-trans (ℕP.≤-reflexive (P.sym (ℕP.*-identityʳ s))) (ℕP.m≤n+m (s ℕ.* 1) d))
  slice′ xs (no nonzero) = ≤-trans (univariate (Vec.map (λ h → evalM h xs) cs)
        (λ all → nonzero (coefficient cs xs (proj₁ picked) all)) S distinct) (ℕP.m≤m+n d (s ℕ.* 0))

  slice : ∀ xs → zeros (λ x → evalM (poly cs) (x ∷ xs)) S ≤ d ℕ.+ s ℕ.* [ does (evalM g xs ≈? 0#) ]
  slice xs = slice′ xs (evalM g xs ≈? 0#)
