{-# OPTIONS --safe --without-K #-}
-- Multivariate polynomials on grids and the Schwartz–Zippel induction, over
-- any commutative ring.
--
-- `MPoly k d`: polynomials in k variables with degree ≤ d in each variable,
-- as nested coefficient vectors; `evalM`; `grid S k` = Sᵏ.
-- `Lift.lifted`: for a decidable predicate N on values ("vanishes") and a
-- list S such that every univariate coefficient vector v with some
-- coefficient outside N has at most d points of S where v(x) ∈ N,
--     s · #{x ∈ Sᵏ : f(x) ∈ N} ≤ k·d·sᵏ   whenever some coefficient of f ∉ N.
-- Step: write f = Σᵢ gᵢ(xs)·xⁱ and fix a coefficient g ∉ N. For each xs the
-- slice has ≤ d points in N unless g(xs) ∈ N, when it has ≤ s; sum over xs
-- and apply induction to g.
-- `nonvanishing`: if moreover d < |S|, a nonzero f has an explicit point of
-- Sᵏ outside N (induction: the chosen coefficient gives xs, then the
-- univariate bound leaves a non-null x ∈ S). Over a domain this is the
-- vanishing lemma: individual degree < |S| and f = 0 on Sᵏ ⇒ f = 0
-- (TauCeti `ker_evalₗ_restrictDegree_natCard_sub_one_eq_bot`, S = 𝔽_q;
-- Alon, Combinatorial Nullstellensatz (1999), Lemma 2.1).
-- Instances: `Algebra.SchwartzZippel` (domains, N = (_≈ 0#)) and
-- `Algebra.GaloisSchwartzZippel` (N(a) = φ(a) ≈ 0 for φ into a domain).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SchwartzZippel.Grid {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s; _^_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base as List using (List; []; _∷_; length; concatMap)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
open import Data.Vec.Relation.Unary.All as VAll using ([]; _∷_)
open import Relation.Nullary using (¬_; Dec; yes; no; does)
open import Relation.Nullary.Decidable using (_×?_)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Unary using () renaming (Decidable to Decidable₁)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring R) as V

-- Finite sums over lists (level-polymorphic).
total : ∀ {a} {A : Set a} → (A → ℕ) → List A → ℕ
total g [] = 0
total g (x ∷ xs) = g x ℕ.+ total g xs

[_] : Bool → ℕ
[ true ] = 1
[ false ] = 0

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

  length-grid : ∀ S k → length (grid S k) ≡ length S ^ k
  length-grid S zero = P.refl
  length-grid S (suc k) = P.trans (length-concat (grid S k)) (P.trans (P.cong (length S ℕ.*_) (length-grid S k)) P.refl)
    where
    length-concat : ∀ (G : List (Vec Carrier k)) → length (concatMap (λ xs → List.map (_∷ xs) S) G) ≡ length S ℕ.* length G
    length-concat [] = P.sym (ℕP.*-zeroʳ (length S))
    length-concat (xs ∷ G) = P.trans (Data.List.Properties.length-++ (List.map (_∷ xs) S))
      (P.trans (P.cong₂ ℕ._+_ (Data.List.Properties.length-map (_∷ xs) S) (length-concat G)) (P.sym (ℕP.*-suc (length S) (length G))))
      where import Data.List.Properties

------------------------------------------------------------------------
-- The induction, for any decidable predicate N ("vanishes") with a
-- univariate bound on the points S.

module Lift {ν} (N : Carrier → Set ν) (N? : Decidable₁ N) where

  nulls : ∀ {a} {A : Set a} → (A → Carrier) → List A → ℕ
  nulls g = total (λ a → [ does (N? (g a)) ])

  -- The zero polynomial: every coefficient vanishes.
  IsZero : ∀ {k d} → MPoly k d → Set ν
  AllZero : ∀ {k d n} → Vec (MPoly k d) n → Set ν
  IsZero (const a) = N a
  IsZero (poly cs) = AllZero cs
  AllZero [] = ⊤
  AllZero (g ∷ cs) = IsZero g × AllZero cs

  isZero? : ∀ {k d} (f : MPoly k d) → Dec (IsZero f)
  allZero? : ∀ {k d n} (cs : Vec (MPoly k d) n) → Dec (AllZero cs)
  isZero? (const a) = N? a
  isZero? (poly cs) = allZero? cs
  allZero? [] = yes tt
  allZero? (g ∷ cs) = isZero? g ×? allZero? cs


  private
    nulls-≤ : ∀ {a} {A : Set a} (g : A → Carrier) xs → nulls g xs ≤ length xs
    nulls-≤ g [] = z≤n
    nulls-≤ g (x ∷ xs) = +-mono-≤ ([ does (N? (g x)) ]≤1) (nulls-≤ g xs)

    -- A nonzero coefficient vector has a nonzero entry.
    find : ∀ {k d n} (cs : Vec (MPoly k d) n) → ¬ AllZero cs → Σ (Fin n) λ i → ¬ IsZero (lookup cs i)
    find [] nz = ⊥-elim (nz tt)
    find (g ∷ cs) nz with isZero? g
    ... | no ¬z = F.zero , ¬z
    ... | yes z = let (i , h) = find cs (λ zs → nz (z , zs)) in F.suc i , h

    coefficient : ∀ {k d n} (cs : Vec (MPoly k d) n) xs i →
      VAll.All N (Vec.map (λ g → evalM g xs) cs) → N (evalM (lookup cs i) xs)
    coefficient (g ∷ cs) xs F.zero (z ∷ _) = z
    coefficient (g ∷ cs) xs (F.suc i) (_ ∷ zs) = coefficient cs xs i zs



  -- Given a univariate bound on S, the multivariate bound follows.
  module _ (S : List Carrier)
    (univariate : ∀ {d} (v : Vec Carrier (suc d)) → ¬ VAll.All N v → nulls (V.eval v) S ≤ d) where

    lifted : ∀ k {d} (f : MPoly k d) → ¬ IsZero f →
      length S ℕ.* nulls (evalM f) (grid S k) ≤ k ℕ.* d ℕ.* length S ^ k
    lifted zero (const c) nz with N? c
    ... | yes z = ⊥-elim (nz z)
    ... | no _ = ≤-reflexive (ℕP.*-zeroʳ (length S))
      where open ℕP using (≤-reflexive)
    lifted (suc k) {d} (poly cs) nz = begin
      s ℕ.* nulls (evalM (poly cs)) (grid S (suc k))
        ≡⟨ P.cong (s ℕ.*_) (P.trans (total-concatMap _ (λ xs → List.map (_∷ xs) S) (grid S k))
             (total-cong (λ xs → total-map _ (_∷ xs) S) (grid S k))) ⟩
      s ℕ.* total (λ xs → nulls (λ x → evalM (poly cs) (x ∷ xs)) S) G
        ≤⟨ *-monoʳ-≤ s (total-mono slice G) ⟩
      s ℕ.* total (λ xs → d ℕ.+ s ℕ.* [ does (N? (evalM g xs)) ]) G
        ≡⟨ P.cong (s ℕ.*_) (P.trans (total-affine d s _ G) (P.cong (λ n → d ℕ.* n ℕ.+ s ℕ.* nulls (evalM g) G) (length-grid S k))) ⟩
      s ℕ.* (d ℕ.* s ^ k ℕ.+ s ℕ.* nulls (evalM g) G)
        ≤⟨ *-monoʳ-≤ s (+-mono-≤ (≤-refl {d ℕ.* s ^ k}) (lifted k g nz-g)) ⟩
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
      slice′ : ∀ xs (dec : Dec (N (evalM g xs))) → nulls (λ x → evalM (poly cs) (x ∷ xs)) S ≤ d ℕ.+ s ℕ.* [ does dec ]
      slice′ xs (yes _) = ≤-trans (nulls-≤ _ S) (≤-trans (ℕP.≤-reflexive (P.sym (ℕP.*-identityʳ s))) (ℕP.m≤n+m (s ℕ.* 1) d))
      slice′ xs (no nonzero) = ≤-trans (univariate (Vec.map (λ h → evalM h xs) cs)
            (λ all → nonzero (coefficient cs xs (proj₁ picked) all))) (ℕP.m≤m+n d (s ℕ.* 0))

      slice : ∀ xs → nulls (λ x → evalM (poly cs) (x ∷ xs)) S ≤ d ℕ.+ s ℕ.* [ does (N? (evalM g xs)) ]
      slice xs = slice′ xs (N? (evalM g xs))


    -- Fewer nulls than points: some point of S is not a null.
    private
      non-null : (g : Carrier → Carrier) → ∀ xs → nulls g xs ℕ.< length xs → Σ Carrier λ x → x ∈ xs × ¬ N (g x)
      non-null g [] ()
      non-null g (x ∷ xs) lt with N? (g x)
      ... | no ¬n = x , here P.refl , ¬n
      ... | yes _ = let (y , y∈ , ¬n) = non-null g xs (ℕP.≤-pred lt) in y , there y∈ , ¬n

    -- If d < |S|, a nonzero f has a point of Sᵏ outside N (constructive
    -- witness; for N = (_≈ 0#) over a domain: a polynomial of individual
    -- degree < |S| vanishing on Sᵏ is zero).
    nonvanishing : ∀ k {d} (f : MPoly k d) → d ℕ.< length S → ¬ IsZero f →
      Σ (Vec Carrier k) λ xs → VAll.All (_∈ S) xs × ¬ N (evalM f xs)
    nonvanishing zero (const c) _ nz = [] , [] , nz
    nonvanishing (suc k) {d} (poly cs) d<s nz =
      let (i , nz-g) = find cs nz
          (xs , xs∈ , ¬n) = nonvanishing k (lookup cs i) d<s nz-g
          v = Vec.map (λ h → evalM h xs) cs
          bound = univariate v (λ all → ¬n (coefficient cs xs i all))
          (x , x∈ , ¬nx) = non-null (V.eval v) S (ℕP.≤-<-trans bound d<s)
      in x ∷ xs , x∈ ∷ xs∈ , ¬nx
