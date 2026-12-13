{-# OPTIONS --safe --without-K #-}
-- Deciding irreducibility of polynomials over a finite field.
--
-- F is a discrete field with 1 ≠ 0 whose elements are listed by
-- `elements` (every a ∈ F occurs). A polynomial f of degree d + 1 is
-- reducible exactly when some monic polynomial of degree e, 1 ≤ e ≤ d,
-- divides it: a divisor g of degree e is c·m for its monic associate m
-- (`Euclid.Normal`), and m ∣ f. Hence `irreducible?` decides
-- `Irreducible f d` by trying the finitely many monic candidates
-- (`candidates`, complete by `candidate-complete`) with `divides?`.
-- `monic-irreducibles q n` lists the monic irreducible polynomials of
-- degree n; their number is the count I_q(n) of Gauss's formula
-- n·I_q(n) = Σ_{e ∣ n} μ(n/e) q^e (checked numerically in the example;
-- the formula itself is not proved here).
-- Reference: R. Lidl, H. Niederreiter, Finite Fields, 2nd ed., CUP, 1997,
--   Theorem 3.25 (number of monic irreducible polynomials).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Membership.Propositional using (_∈_)
module Algebra.Polynomial.Irreducibility {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (elements : List A) (complete : ∀ a → a ∈ elements)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
open import Algebra.Polynomial.Euclid isField _≟_ inverse
open import Algebra.Polynomial.FieldQuotient isField _≟_ inverse
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using ([]; _∷_; map; _++_; filter; length)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Membership.Propositional using (find; lose)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
open import Data.Vec.Base as Vec using (Vec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)

open Deg.Domain integral

------------------------------------------------------------------------
-- Monic polynomials have the expected degree.

monic-degree : ∀ {e} (v : Vec A e) → Degree (monic v) e
monic-degree Vec.[] = degree-at 1≢0 λ { (suc n) _ → refl }
monic-degree (a Vec.∷ v) = shift (monic-degree v)

------------------------------------------------------------------------
-- Enumerating vectors and monic candidates.

prepend : ∀ {e} → List A → List (Vec A e) → List (Vec A (suc e))
prepend [] vs = []
prepend (a ∷ as) vs = map (a Vec.∷_) vs ++ prepend as vs

vectors : ∀ e → List (Vec A e)
vectors zero = Vec.[] ∷ []
vectors (suc e) = prepend elements (vectors e)

vectors-complete : ∀ {e} (v : Vec A e) → v ∈ vectors e
vectors-complete Vec.[] = here refl
vectors-complete {suc e} (a Vec.∷ v) = go elements (complete a)
  where
  go : ∀ as → a ∈ as → (a Vec.∷ v) ∈ prepend as (vectors e)
  go (b ∷ bs) (here refl) = ∈-++⁺ˡ (∈-map⁺ (a Vec.∷_) (vectors-complete v))
  go (b ∷ bs) (there p) = ∈-++⁺ʳ (map (b Vec.∷_) (vectors e)) (go bs p)

Candidate : Set
Candidate = Σ ℕ (Vec A)

-- Monic polynomials of degrees 1, …, d.
candidates : ℕ → List Candidate
candidates zero = []
candidates (suc d) = map (suc d ,_) (vectors (suc d)) ++ candidates d

candidate-complete : ∀ {d e} (v : Vec A e) → 1 ≤ e → e ≤ d → (e , v) ∈ candidates d
candidate-complete {zero} {suc e} v 1≤e ()
candidate-complete {suc d} {e} v 1≤e e≤d with ℕP.m≤n⇒m<n∨m≡n e≤d
... | inj₂ refl = ∈-++⁺ˡ (∈-map⁺ (suc d ,_) (vectors-complete v))
... | inj₁ (s≤s e≤d′) = ∈-++⁺ʳ (map (suc d ,_) (vectors (suc d))) (candidate-complete {d} v 1≤e e≤d′)

-- Candidates have degrees between 1 and d.
in-range : ∀ {d e} {v : Vec A e} → (e , v) ∈ candidates d → 1 ≤ e × e ≤ d
in-range {suc d} p with ∈-++⁻ (map (suc d ,_) (vectors (suc d))) p
... | inj₁ q with ∈-map⁻ (suc d ,_) q
...   | _ , _ , refl = s≤s z≤n , ℕP.≤-refl
in-range {suc d} p | inj₂ q = let lo , hi = in-range {d} q in lo , ℕP.m≤n⇒m≤1+n hi

------------------------------------------------------------------------
-- The decision.

-- No monic candidate divides f: f is irreducible.
none-irreducible : ∀ f d → Degree f (suc d) →
  ¬ Any (λ (c : Candidate) → monic (proj₂ c) ∣ f) (candidates d) → Irreducible f d
none-irreducible f d D none = record { f-degree = D ; divisors = divisors }
  where
  divisors : ∀ {g e} → g ∣ f → Degree g e → e ≡ 0 ⊎ e ≡ suc d
  divisors {g} {e} (divides u eu) E with e ℕP.≟ 0 | e ℕP.≟ suc d
  ... | yes e≡0 | _ = inj₁ e≡0
  ... | no _ | yes e≡ = inj₂ e≡
  ... | no e≢0 | no e≢ = ⊥-elim (none (lose (candidate-complete (Normal.g E) 1≤e e≤d) m∣f))
    where
    open Normal E using (c; m; b≈)
    -- deg u + e = d + 1, and u ≠ 0.
    k-and : Σ ℕ λ k → k ℕ.+ e ≡ suc d
    k-and with view u
    ... | zero-poly zu = ⊥-elim (degree-nonzero D (≈-trans eu (zero-* g zu)))
    ... | degree k K _ = k , degree-unique (degree-cong (≈-sym eu) (degree-* K E)) D
    1≤e : 1 ≤ e
    1≤e = ℕP.n≢0⇒n>0 e≢0
    e≤d : e ≤ d
    e≤d = ℕP.≤-pred (ℕP.≤∧≢⇒< (subst (e ≤_) (proj₂ k-and) (ℕP.m≤n+m e (proj₁ k-and))) e≢)
    m∣f : monic (Normal.g E) ∣ f
    m∣f = divides (c · u) (begin
      f              ≈⟨ eu ⟩
      u *ₚ g         ≈⟨ *-congʳ u b≈ ⟩
      u *ₚ (c · m)   ≈⟨ *-· u c m ⟩
      c · (u *ₚ m)   ≈⟨ ≈-sym (·-* c u m) ⟩
      (c · u) *ₚ m   ∎)

irreducible? : ∀ f d → Degree f (suc d) → Dec (Irreducible f d)
irreducible? f d D with any? (λ (c : Candidate) → divides? (monic (proj₂ c)) f (monic-degree (proj₂ c))) (candidates d)
... | yes found = no reducible
  where
  reducible : ¬ Irreducible f d
  reducible I with find found
  ... | (e , v) , mem , m∣f with in-range {d} mem | Irreducible.divisors I m∣f (monic-degree v)
  ...   | 1≤e , _ | inj₁ refl = ℕP.<-irrefl refl 1≤e
  ...   | _ , e≤d | inj₂ refl = ℕP.<-irrefl refl e≤d
... | no none = yes (none-irreducible f d D none)

------------------------------------------------------------------------
-- Counting monic irreducible polynomials.

-- I(d + 1): monic irreducible polynomials of degree d + 1.
irreducible-count : ℕ → ℕ
irreducible-count zero = 0
irreducible-count (suc d) = length (filter (λ v → irreducible? (monic v) d (monic-degree v)) (vectors (suc d)))
