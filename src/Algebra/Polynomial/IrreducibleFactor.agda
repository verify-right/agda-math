{-# OPTIONS --safe --without-K #-}
-- Every nonconstant polynomial over a finite field has an irreducible
-- factor, computed by the divisor search of `Irreducibility`.
--
-- `factor-or-irreducible`: f of degree d + 1 is irreducible, or a monic
-- polynomial of degree e with 1 ≤ e ≤ d divides f; the divisor is the
-- one found by `irreducible?`, not derived from a negated statement.
-- `irreducible-factor`: by induction on the degree, f has a divisor g of
-- degree e + 1 with `Irreducible g e`.
-- Reference: R. Lidl, H. Niederreiter, Finite Fields, 2nd ed., CUP, 1997,
--   Theorem 1.59 (unique factorization in F[X]); here only existence of
--   an irreducible factor, computed constructively.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Membership.Propositional using (_∈_)
module Algebra.Polynomial.IrreducibleFactor {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (elements : List A) (complete : ∀ a → a ∈ elements)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Euclid isField _≟_ inverse
open import Algebra.Polynomial.FieldQuotient isField _≟_ inverse
open import Algebra.Polynomial.Irreducibility isField _≟_ inverse 1≢0 elements complete
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Membership.Propositional using (find)
open import Data.List.Relation.Unary.Any using (any?)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl)

-- A monic divisor of degree e with 1 ≤ e ≤ d.
record ProperDivisor (f : Poly) (d : ℕ) : Set where
  field
    e : ℕ
    v : Vec A e
    low : 1 ≤ e
    high : e ≤ d
    divides-f : monic v ∣ f

factor-or-irreducible : ∀ f d → Degree f (suc d) → Irreducible f d ⊎ ProperDivisor f d
factor-or-irreducible f d D
  with any? (λ (c : Candidate) → divides? (monic (proj₂ c)) f (monic-degree (proj₂ c))) (candidates d)
... | yes found with find found
...   | (e , v) , mem , m∣f = inj₂ (record { e = e ; v = v ; low = proj₁ (in-range {d} mem)
                                         ; high = proj₂ (in-range {d} mem) ; divides-f = m∣f })
factor-or-irreducible f d D | no none = inj₁ (none-irreducible f d D none)

-- Divisibility is transitive.
∣-trans : ∀ {g h f} → g ∣ h → h ∣ f → g ∣ f
∣-trans (divides u eu) (divides w ew) = divides (w *ₚ u) (≈-trans ew (≈-trans (*-congʳ w eu) (≈-sym (*-assoc w u _))))

-- An irreducible divisor of degree e + 1.
record IrreducibleFactor (f : Poly) : Set where
  field
    g : Poly
    e : ℕ
    irreducible : Irreducible g e
    divides-f : g ∣ f

private
  search : ∀ fuel f d → d ≤ fuel → Degree f (suc d) → IrreducibleFactor f
  search fuel f d le D with factor-or-irreducible f d D
  ... | inj₁ I = record { g = f ; e = d ; irreducible = I ; divides-f = divides (const 𝟙) (≈-sym (*-identityˡ f)) }
  search (suc fuel) f d le D | inj₂ p with ProperDivisor.e p | ProperDivisor.v p | ProperDivisor.low p
    | ProperDivisor.high p | ProperDivisor.divides-f p
  ... | zero | _ | () | _ | _
  ... | suc e′ | v | _ | high | m∣f with search fuel (monic v) e′ (ℕP.≤-pred (ℕP.≤-trans high le)) (monic-degree v)
  ...   | r = record { g = IrreducibleFactor.g r ; e = IrreducibleFactor.e r
                     ; irreducible = IrreducibleFactor.irreducible r
                     ; divides-f = ∣-trans (IrreducibleFactor.divides-f r) m∣f }
  search zero f d le D | inj₂ p = ⊥-elim (ℕP.<-irrefl refl
    (ℕP.≤-trans (ProperDivisor.low p) (ℕP.≤-trans (ProperDivisor.high p) le)))

irreducible-factor : ∀ f d → Degree f (suc d) → IrreducibleFactor f
irreducible-factor f d = search d f d ℕP.≤-refl
