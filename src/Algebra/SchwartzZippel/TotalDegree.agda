{-# OPTIONS --safe --without-K #-}
-- Schwartz–Zippel for total degree.
--
-- On the grid Sᵏ with s = |S| separated points, a polynomial f ≠ 0 of total
-- degree ≤ D vanishes at at most D·s^(k−1) points:
--     s · #{x ∈ Sᵏ : f(x) = 0} ≤ D · sᵏ            (`total-degree`),
-- i.e. Pr_{x ← Sᵏ}[f(x) = 0] ≤ D/s (no `min(1, ·)` is needed for the
-- counting form; the probability is at most 1 trivially).
-- Representation: `Grid.MPoly k d` with `TD f D`: for f = Σᵢ cᵢ(xs)·xⁱ the
-- coefficient cᵢ has total degree ≤ D − i, and cᵢ = 0 for i > D.
-- Step: let t be the largest index with cₜ ≠ 0, so t ≤ D and cₜ has total
-- degree ≤ D − t. For each xs the slice in x has at most t zeros if
-- cₜ(xs) ≠ 0 (univariate bound for the truncation at t) and at most s
-- zeros otherwise, so Z(f) ≤ t·s^(k−1) + s·Z(cₜ) and induction gives
-- s·Z(f) ≤ s·(t + (D − t))·s^(k−1)·... = D·sᵏ.
-- Instances: `Algebra.SchwartzZippel` (domains) and
-- `Algebra.UnitSeparatedRoots` (unit-separated nodes over any ring).
-- This refines `schwartz-zippel` (k·d·sᵏ for individual degrees ≤ d): a
-- polynomial with individual degrees ≤ d has total degree ≤ k·d.
-- Reference: J. T. Schwartz, J. ACM 27 (1980), Lemma 1 (total-degree form);
--   R. Zippel, EUROSAM 1979. Constructive counting adaptation.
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
module Algebra.SchwartzZippel.TotalDegree {c ℓ r} (R : CommutativeRing c ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (Sep : Rel (CommutativeRing.Carrier R) r)
  (bound : ∀ {d} (p : Polynomial.DenseLaws.Poly R d) → (Polynomial.Roots.Zero R p → ⊥) →
     (xs : List (CommutativeRing.Carrier R)) → AllPairs Sep xs →
     All (λ x → CommutativeRing._≈_ R (Polynomial.DenseLaws.eval R p x) (CommutativeRing.0# R)) xs → length xs ≤ d) where

open CommutativeRing R hiding (zero)
open import Algebra.SchwartzZippel.FromRoots R _≈?_ Sep bound public
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; _^_; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base as List using (List; []; _∷_; length; concatMap)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
open import Data.Vec.Relation.Unary.All as VAll using ([]; _∷_)
open import Relation.Nullary using (¬_; Dec; yes; no; does)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring R) as V
open import Polynomial.DenseLaws R using ()

private
  module L = Lift (_≈ 0#) (_≈? 0#)

------------------------------------------------------------------------
-- Zero polynomials evaluate to zero

private
  zero-vec : ∀ {n} (w : Vec Carrier n) → VAll.All (_≈ 0#) w → ∀ x → V.eval w x ≈ 0#
  zero-vec [] [] x = refl
  zero-vec (a ∷ w) (a0 ∷ ws) x = trans (+-cong a0 (trans (*-cong refl (zero-vec w ws x)) (zeroʳ x))) (+-identityˡ 0#)

  all-of : ∀ {n} (w : Vec Carrier n) → (∀ j → lookup w j ≈ 0#) → VAll.All (_≈ 0#) w
  all-of [] h = []
  all-of (a ∷ w) h = h F.zero ∷ all-of w (λ j → h (F.suc j))

  mutual
    iszero-eval : ∀ {k d} (f : MPoly k d) → IsZero f → ∀ xs → evalM f xs ≈ 0#
    iszero-eval (const a) z [] = z
    iszero-eval (poly cs) z (x ∷ xs) = zero-vec _ (allzero-eval cs z xs) x

    allzero-eval : ∀ {k d n} (cs : Vec (MPoly k d) n) → L.AllZero cs → ∀ xs → VAll.All (_≈ 0#) (Vec.map (λ g → evalM g xs) cs)
    allzero-eval [] _ xs = []
    allzero-eval (g ∷ cs) (z , zs) xs = iszero-eval g z xs ∷ allzero-eval cs zs xs

------------------------------------------------------------------------
-- Zeros of a slice with top nonzero coefficient at index i: at most i

private
  truncate : ∀ {n} (v : Vec Carrier (suc n)) (i : Fin (suc n)) → Vec Carrier (suc (toℕ i))
  truncate (a ∷ v) F.zero = a ∷ []
  truncate (a ∷ b ∷ v) (F.suc i) = a ∷ truncate (b ∷ v) i

  eval-truncate : ∀ {n} (v : Vec Carrier (suc n)) (i : Fin (suc n)) →
    (∀ j → toℕ i < toℕ j → lookup v j ≈ 0#) → ∀ x → V.eval v x ≈ V.eval (truncate v i) x
  eval-truncate (a ∷ w) F.zero tail0 x =
    +-cong refl (*-cong refl (zero-vec w (all-of _ (λ j → tail0 (F.suc j) (s≤s z≤n))) x))
  eval-truncate (a ∷ b ∷ w) (F.suc i) tail0 x =
    +-cong refl (*-cong refl (eval-truncate (b ∷ w) i (λ j lt → tail0 (F.suc j) (s≤s lt)) x))

  truncate-nonzero : ∀ {n} (v : Vec Carrier (suc n)) (i : Fin (suc n)) → ¬ (lookup v i ≈ 0#) → ¬ VAll.All (_≈ 0#) (truncate v i)
  truncate-nonzero (a ∷ v) F.zero nz (a0 ∷ []) = nz a0
  truncate-nonzero (a ∷ b ∷ v) (F.suc i) nz (_ ∷ rest) = truncate-nonzero (b ∷ v) i nz rest

  zeros-cong : ∀ (g h : Carrier → Carrier) → (∀ x → g x ≈ h x) → ∀ xs → zeros g xs ≡ zeros h xs
  zeros-cong g h e [] = P.refl
  zeros-cong g h e (x ∷ xs) = P.cong₂ ℕ._+_ (head (g x ≈? 0#) (h x ≈? 0#) (e x)) (zeros-cong g h e xs)
    where
    head : ∀ {a b} (da : Dec (a ≈ 0#)) (db : Dec (b ≈ 0#)) → a ≈ b → [ does da ] ≡ [ does db ]
    head (yes _) (yes _) _ = P.refl
    head (no _) (no _) _ = P.refl
    head (yes a0) (no b≠0) ab = ⊥-elim (b≠0 (trans (sym ab) a0))
    head (no a≠0) (yes b0) ab = ⊥-elim (a≠0 (trans ab b0))

  slice-bound : ∀ {n} (v : Vec Carrier (suc n)) (i : Fin (suc n)) → ¬ (lookup v i ≈ 0#) →
    (∀ j → toℕ i < toℕ j → lookup v j ≈ 0#) → (S : List Carrier) → AllPairs Sep S → zeros (V.eval v) S ≤ toℕ i
  slice-bound v i nz tail0 S sep = P.subst (_≤ _) (P.sym (zeros-cong _ _ (eval-truncate v i tail0) S))
    (univariate (truncate v i) (truncate-nonzero v i nz) S sep)

------------------------------------------------------------------------
-- Total degree on `MPoly`

-- Coefficient i of f = Σ cᵢ(xs)·xⁱ has total degree ≤ D − i; cᵢ = 0 for i > D.
TD : ∀ {k d} → MPoly k d → ℕ → Set ℓ
TD {zero} (const a) D = ⊤
TD {suc k} {d} (poly cs) D = ∀ i → (toℕ i ≤ D → TD {k} (lookup cs i) (D ∸ toℕ i)) × (D < toℕ i → IsZero (lookup cs i))

private
  all-zero-lookup : ∀ {k d n} (cs : Vec (MPoly k d) n) → L.AllZero cs → ∀ j → IsZero (lookup cs j)
  all-zero-lookup (g ∷ cs) (z , zs) F.zero = z
  all-zero-lookup (g ∷ cs) (z , zs) (F.suc j) = all-zero-lookup cs zs j

  -- The index of the last nonzero coefficient.
  last-nonzero : ∀ {k d n} (cs : Vec (MPoly k d) (suc n)) → ¬ L.AllZero cs →
    Σ (Fin (suc n)) λ i → ¬ IsZero (lookup cs i) × (∀ j → toℕ i < toℕ j → IsZero (lookup cs j))
  last-nonzero (g ∷ []) nz with isZero? g
  ... | yes z = ⊥-elim (nz (z , tt))
  ... | no ¬z = F.zero , ¬z , λ { F.zero () }
  last-nonzero (g ∷ h ∷ cs) nz with L.allZero? (h ∷ cs)
  ... | yes zs = F.zero , (λ z → nz (z , zs)) , λ { (F.suc j) _ → all-zero-lookup (h ∷ cs) zs j }
  ... | no nzs with last-nonzero (h ∷ cs) nzs
  ...   | i , nzi , above = F.suc i , nzi , λ { (F.suc j) (s≤s lt) → above j lt }

------------------------------------------------------------------------
-- Counting lemmas (restated from `Algebra.SchwartzZippel.Grid`)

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
  total-mono le (x ∷ xs) = ℕP.+-mono-≤ (le x) (total-mono le xs)

  total-cong : ∀ {a} {A : Set a} {u v : A → ℕ} → (∀ x → u x ≡ v x) → ∀ xs → total u xs ≡ total v xs
  total-cong e [] = P.refl
  total-cong e (x ∷ xs) = P.cong₂ ℕ._+_ (e x) (total-cong e xs)

  total-affine : ∀ {a} {A : Set a} d s (h : A → ℕ) xs → total (λ x → d ℕ.+ s ℕ.* h x) xs ≡ d ℕ.* length xs ℕ.+ s ℕ.* total h xs
  total-affine d s h [] = P.cong₂ ℕ._+_ (P.sym (ℕP.*-zeroʳ d)) (P.sym (ℕP.*-zeroʳ s))
  total-affine d s h (x ∷ xs) = P.trans (P.cong ((d ℕ.+ s ℕ.* h x) ℕ.+_) (total-affine d s h xs))
    (step d s (h x) (length xs) (total h xs))
    where
    open import Data.Nat.Tactic.RingSolver using (solve-∀)
    step : ∀ d s a n t → (d ℕ.+ s ℕ.* a) ℕ.+ (d ℕ.* n ℕ.+ s ℕ.* t) ≡ d ℕ.* suc n ℕ.+ s ℕ.* (a ℕ.+ t)
    step = solve-∀

  length-grid : ∀ S k → length (grid S k) ≡ length S ^ k
  length-grid S zero = P.refl
  length-grid S (suc k) = P.trans (length-concat (grid S k)) (P.cong (length S ℕ.*_) (length-grid S k))
    where
    import Data.List.Properties as LP
    length-concat : ∀ (G : List (Vec Carrier k)) → length (concatMap (λ xs → List.map (_∷ xs) S) G) ≡ length S ℕ.* length G
    length-concat [] = P.sym (ℕP.*-zeroʳ (length S))
    length-concat (xs ∷ G) = P.trans (LP.length-++ (List.map (_∷ xs) S))
      (P.trans (P.cong₂ ℕ._+_ (LP.length-map (_∷ xs) S) (length-concat G)) (P.sym (ℕP.*-suc (length S) (length G))))

------------------------------------------------------------------------
-- The bound

private
  zeros-≤ : ∀ (g : Carrier → Carrier) xs → zeros g xs ≤ length xs
  zeros-≤ g [] = z≤n
  zeros-≤ g (x ∷ xs) = ℕP.+-mono-≤ (bool≤1 (g x ≈? 0#)) (zeros-≤ g xs)
    where
    bool≤1 : ∀ {a} (d : Dec (a ≈ 0#)) → [ does d ] ≤ 1
    bool≤1 (yes _) = ℕP.≤-refl
    bool≤1 (no _) = z≤n

  arith : ∀ s t u p → s ℕ.* (t ℕ.* p ℕ.+ u ℕ.* p) ≡ (t ℕ.+ u) ℕ.* (s ℕ.* p)
  arith = solve-∀
    where open import Data.Nat.Tactic.RingSolver using (solve-∀)

  lookup-map : ∀ {n} {A B : Set c} (f : A → B) (v : Vec A n) j → lookup (Vec.map f v) j ≡ f (lookup v j)
  lookup-map f (a ∷ v) F.zero = P.refl
  lookup-map f (a ∷ v) (F.suc j) = lookup-map f v j

total-degree : ∀ k {d} (f : MPoly k d) D → TD f D → ¬ IsZero f → (S : List Carrier) → AllPairs Sep S →
  length S ℕ.* zeros (evalM f) (grid S k) ≤ D ℕ.* length S ^ k
total-degree zero (const a) D _ nz S sep with a ≈? 0#
... | yes z = ⊥-elim (nz z)
... | no _ = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.*-zeroʳ (length S))) z≤n
total-degree (suc k) {d} (poly cs) D td nz S sep = begin
  s ℕ.* zeros (evalM (poly cs)) (grid S (suc k))
    ≡⟨ P.cong (s ℕ.*_) (P.trans (total-concatMap _ (λ xs → List.map (_∷ xs) S) (grid S k))
         (total-cong (λ xs → total-map _ (_∷ xs) S) (grid S k))) ⟩
  s ℕ.* total (λ xs → zeros (λ x → evalM (poly cs) (x ∷ xs)) S) G
    ≤⟨ ℕP.*-monoʳ-≤ s (total-mono slice G) ⟩
  s ℕ.* total (λ xs → t ℕ.+ s ℕ.* [ does (evalM g xs ≈? 0#) ]) G
    ≡⟨ P.cong (s ℕ.*_) (P.trans (total-affine t s _ G) (P.cong (λ n → t ℕ.* n ℕ.+ s ℕ.* zeros (evalM g) G) (length-grid S k))) ⟩
  s ℕ.* (t ℕ.* s ^ k ℕ.+ s ℕ.* zeros (evalM g) G)
    ≤⟨ ℕP.*-monoʳ-≤ s (ℕP.+-mono-≤ (ℕP.≤-refl {t ℕ.* s ^ k}) ih) ⟩
  s ℕ.* (t ℕ.* s ^ k ℕ.+ (D ∸ t) ℕ.* s ^ k)
    ≡⟨ arith s t (D ∸ t) (s ^ k) ⟩
  (t ℕ.+ (D ∸ t)) ℕ.* (s ℕ.* s ^ k)
    ≡⟨ P.cong (ℕ._* (s ℕ.* s ^ k)) (ℕP.m+[n∸m]≡n t≤D) ⟩
  D ℕ.* (s ℕ.* s ^ k) ∎
  where
  open ℕP.≤-Reasoning
  s = length S
  G = grid S k
  picked = last-nonzero cs (λ z → nz z)
  i = proj₁ picked
  t = toℕ i
  g = lookup cs i
  nz-g : ¬ IsZero g
  nz-g = proj₁ (proj₂ picked)
  above : ∀ j → t < toℕ j → IsZero (lookup cs j)
  above = proj₂ (proj₂ picked)
  t≤D : t ≤ D
  t≤D = ℕP.≮⇒≥ (λ lt → nz-g (proj₂ (td i) lt))
  ih : s ℕ.* zeros (evalM g) G ≤ (D ∸ t) ℕ.* s ^ k
  ih = total-degree k g (D ∸ t) (proj₁ (td i) t≤D) nz-g S sep

  slice′ : ∀ xs (dec : Dec (evalM g xs ≈ 0#)) → zeros (λ x → evalM (poly cs) (x ∷ xs)) S ≤ t ℕ.+ s ℕ.* [ does dec ]
  slice′ xs (yes z) = ℕP.≤-trans (zeros-≤ _ S)
    (ℕP.≤-trans (ℕP.≤-reflexive (P.sym (ℕP.*-identityʳ s))) (ℕP.m≤n+m (s ℕ.* 1) t))
  slice′ xs (no nonz) = ℕP.≤-trans (slice-bound v i nz-v tail0 S sep) (ℕP.m≤m+n t (s ℕ.* 0))
    where
    v = Vec.map (λ h → evalM h xs) cs
    nz-v : ¬ (lookup v i ≈ 0#)
    nz-v e = nonz (P.subst (_≈ 0#) (lookup-map (λ h → evalM h xs) cs i) e)
    tail0 : ∀ j → t < toℕ j → lookup v j ≈ 0#
    tail0 j lt = P.subst (_≈ 0#) (P.sym (lookup-map (λ h → evalM h xs) cs j)) (iszero-eval (lookup cs j) (above j lt) xs)

  slice : ∀ xs → zeros (λ x → evalM (poly cs) (x ∷ xs)) S ≤ t ℕ.+ s ℕ.* [ does (evalM g xs ≈? 0#) ]
  slice xs = slice′ xs (evalM g xs ≈? 0#)
