{-# OPTIONS --safe --without-K #-}
-- Gao decoding of evaluation codes, evaluation side.
--
-- Let x₁, …, x_n be distinct points of a field, m = Π(X − xᵢ), and let a be
-- the interpolant of a received word y (a(xᵢ) = y(xᵢ)). The code
-- consists of the evaluations of the polynomials f with deg f < k₀. The
-- Hamming distance of f from y is the number of points where f(xᵢ) ≠ y(xᵢ).
--
-- Completeness (`complete`): if deg f < k₀, the distance of f from y is at
-- most e and n ≥ k₀ + 2e, then the Euclidean run of
-- `Algebra.Polynomial.RationalReconstruction.reconstruct` on (m, a) with
-- k = k₀ + e returns (r, t) with r = f·t. The error locator
-- E = Π_{f(xᵢ) ≠ y(xᵢ)} (X − xᵢ) has degree ≤ e and satisfies m ∣ E·(a − f),
-- since E·(a − f) vanishes at every xᵢ; `decode` then gives the identity.
-- Reference: S. Gao, A new algorithm for decoding Reed–Solomon codes, in
--   Communications, Information and Network Security, Kluwer, 2003, 55–68.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Codes.GaoDecoding {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
import Ring.IntegerSolver polyRing as P
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Roots isField _≟_ using (lin; eval-lin; pow; root-factor; module Domain)
open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse 1≢0
  using (Below; below; vanish; below-mono; degree-below; below-degree; below-+; below-neg; reconstruct; Result; decode; div)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using ()
  renaming (*-assoc to *-assocᴬ; *-identityʳ to *-idʳᴬ; zeroˡ to zeroˡᴬ; zeroʳ to zeroʳᴬ)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length; map; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Properties as ListP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
open import Relation.Nullary using (¬_; yes; no; does; Dec)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

private
  integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 (trans (sym (*-idʳᴬ a))
    (trans (cong (a *_) (sym (proj₂ (inverse b b≢0))))
      (trans (sym (*-assocᴬ a b b′)) (trans (cong (_* b′) ab≡0) (zeroˡᴬ b′)))))
    where b′ = proj₁ (inverse b b≢0)

open Domain 1≢0 integral using (Roots; factors; total; Distinct; factors-degree; product-divides; degree-*; roots-bound)

------------------------------------------------------------------------
-- The vanishing polynomial of a list of points

rootsOf : List A → Roots
rootsOf = map (_, 1)

vanishing : List A → Poly
vanishing xs = factors (rootsOf xs)

total-rootsOf : ∀ xs → total (rootsOf xs) ≡ length xs
total-rootsOf [] = refl
total-rootsOf (x ∷ xs) = cong suc (total-rootsOf xs)

vanishing-degree : ∀ xs → Degree (vanishing xs) (length xs)
vanishing-degree xs = subst (Degree (vanishing xs)) (total-rootsOf xs) (factors-degree (rootsOf xs))

distinct-rootsOf : ∀ {xs} → AllPairs _≢_ xs → Distinct (rootsOf xs)
distinct-rootsOf d = AllPairsP.map⁺ (AllPairs.map id d)

-- The vanishing polynomial vanishes on its points.
eval-vanishing : ∀ {xs x} → x ∈ xs → eval (vanishing xs) x ≡ 0#
eval-vanishing {b ∷ bs} (here refl) = trans (eval-* (pow (lin b) 1) (vanishing bs) b)
  (trans (cong (_* eval (vanishing bs) b) (trans (eval-* (lin b) (const 1#) b)
    (trans (cong (_* eval (const 1#) b) (trans (eval-lin b b) (solve 1 (λ b → b :+ :- b := con (+ 0)) refl b)))
      (zeroˡᴬ _)))) (zeroˡᴬ _))
eval-vanishing {b ∷ bs} {x} (there x∈) = trans (eval-* (pow (lin b) 1) (vanishing bs) x)
  (trans (cong (eval (pow (lin b) 1) x *_) (eval-vanishing x∈)) (zeroʳᴬ _))

------------------------------------------------------------------------
-- Hamming distance from a received word

module Word (y : A → A) where

  P : Poly → A → Set
  P f x = ¬ (eval f x ≡ y x)

  P? : ∀ f x → _
  P? f x = ¬? (eval f x ≟ y x)

  -- The points where f disagrees with y.
  bad : Poly → List A → List A
  bad f xs = filter (P? f) xs

  distance : Poly → List A → ℕ
  distance f xs = length (bad f xs)

  bad-distinct : ∀ f {xs} → AllPairs _≢_ xs → AllPairs _≢_ (bad f xs)
  bad-distinct f d = AllPairsP.filter⁺ (P? f) d

  -- Gao's locator argument: E·(a − f) vanishes at every point.
  locator-divides : ∀ {xs} → AllPairs _≢_ xs → ∀ a f → (∀ {x} → x ∈ xs → eval a x ≡ y x) →
    ∃ λ c → (vanishing (bad f xs) *ₚ (a +ₚ (-ₚ f))) ≈ₚ c *ₚ vanishing xs
  locator-divides {xs} dist a f ia with product-divides (vanishing (bad f xs) *ₚ (a +ₚ (-ₚ f))) (rootsOf xs)
    (distinct-rootsOf dist) (divs xs (λ m → m))
    where
    G : Poly
    G = vanishing (bad f xs) *ₚ (a +ₚ (-ₚ f))
    -- G vanishes at x ∈ xs: at a bad point through E, elsewhere through a − f.
    zero-at : ∀ {x} → x ∈ xs → eval G x ≡ 0#
    zero-at {x} m with eval f x ≟ y x
    ... | no ne = trans (eval-* (vanishing (bad f xs)) (a +ₚ (-ₚ f)) x)
      (trans (cong (_* _) (eval-vanishing (∈-filter⁺ (P? f) m ne))) (zeroˡᴬ _))
    ... | yes e = trans (eval-* (vanishing (bad f xs)) (a +ₚ (-ₚ f)) x)
      (trans (cong (eval (vanishing (bad f xs)) x *_) (trans (eval-+ a (-ₚ f) x)
        (trans (cong₂ _+_ (ia m) (eval-neg f x)) (trans (cong (_+ _) (sym e)) (solve 1 (λ u → u :+ :- u := con (+ 0)) refl (eval f x))))))
        (zeroʳᴬ _))
    one : ∀ {x} → x ∈ xs → pow (lin x) 1 ∣ G
    one {x} m = divides (_∣_.quotient r) (≈-trans (_∣_.equation r) (*-congʳ (_∣_.quotient r) (≈-sym (CommutativeRing.*-identityʳ polyRing (lin x)))))
      where r = root-factor x G (zero-at m)
    divs : ∀ ys → (∀ {x} → x ∈ ys → x ∈ xs) → All (λ r → pow (lin (proj₁ r)) (proj₂ r) ∣ G) (rootsOf ys)
    divs [] sub = []
    divs (x ∷ ys) sub = one (sub (here refl)) ∷ divs ys (λ m → sub (there m))
  ... | divides c e = c , e

------------------------------------------------------------------------
-- Completeness of the Euclidean step

complete : ∀ {xs a y f k₀ e} → AllPairs _≢_ xs → (∀ {x} → x ∈ xs → eval a x ≡ y x) → Below f k₀ →
  Word.distance y f xs ≤ e → (le : k₀ ℕ.+ e ℕ.+ e ≤ length xs) →
  Result.r (reconstruct (vanishing xs) a (length xs) (k₀ ℕ.+ e) (vanishing-degree xs) (ℕP.≤-trans (ℕP.m≤m+n (k₀ ℕ.+ e) e) le))
  ≈ₚ f *ₚ Result.t (reconstruct (vanishing xs) a (length xs) (k₀ ℕ.+ e) (vanishing-degree xs) (ℕP.≤-trans (ℕP.m≤m+n (k₀ ℕ.+ e) e) le))
complete {xs} {a} {y} {f} {k₀} {e} dist ia Bf d≤e le =
  decode {E = vanishing (Word.bad y f xs)} {c = proj₁ (Word.locator-divides y dist a f ia)} (vanishing-degree xs) le Bf
    (below-mono (s≤s d≤e) (degree-below (vanishing-degree (Word.bad y f xs))))
    (degree-nonzero (vanishing-degree (Word.bad y f xs))) (proj₂ (Word.locator-divides y dist a f ia))

------------------------------------------------------------------------
-- Division is unique: f·t = q·t + rem with rem below deg t forces f = q

quotient-unique : ∀ {t d f q rem} → Degree t d → Below rem d → f *ₚ t ≈ₚ q *ₚ t +ₚ rem → (f ≈ₚ q) × (rem ≈ₚ [])
quotient-unique {t} {d} {f} {q} {rem} Dt Br eq = go (view (f +ₚ (-ₚ q)))
  where
  eqd : (f +ₚ (-ₚ q)) *ₚ t ≈ₚ rem
  eqd = ≈-trans (P.solve 3 (λ f q t → (f P.:+ P.:- q) P.:* t P.:= f P.:* t P.:+ P.:- (q P.:* t)) ≈-refl f q t)
    (≈-trans (+-cong {f *ₚ t} {q *ₚ t +ₚ rem} {(-ₚ (q *ₚ t))} {(-ₚ (q *ₚ t))} eq ≈-refl)
      (P.solve 2 (λ qt rem → (qt P.:+ rem) P.:+ P.:- qt P.:= rem) ≈-refl (q *ₚ t) rem))
  go : View (f +ₚ (-ₚ q)) → (f ≈ₚ q) × (rem ≈ₚ [])
  go (zero-poly z) = sub-zero f q z , ≈-trans (≈-sym eqd) (zero-* {f +ₚ (-ₚ q)} t z)
  go (degree e₀ E _) = ⊥-elim (ℕP.<⇒≱ (below-degree (degree-cong eqd (degree-* E Dt)) Br) (ℕP.m≤n+m d e₀))
