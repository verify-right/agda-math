{-# OPTIONS --safe --without-K #-}
-- A tower 𝔽₂ ⊂ 𝔽₄ ⊂ 𝔽₁₆.
-- 𝔽₄ = 𝔽₂[X]/(X² + X + 1) on canonical representatives (a, b) ↦ a + bX
-- is a discrete field (`𝔽₄-field`, `inverse₄`). Over it, trial division
-- finds 6 monic irreducible quadratics (`quadratics`), as Gauss's formula
-- predicts: (4² − 4)/2 = 6; each gives 𝔽₁₆ = 𝔽₄[Y]/(g).
module Algebra.Polynomial.CanonicalQuotientExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Vec.Base as Vec using (Vec)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

open CommutativeRing 𝔽₂ using (_*_; 1#) renaming (isCommutativeRing to 𝔽₂-ring)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl

open import Algebra.Polynomial.Base 𝔽₂-ring
open import Algebra.Polynomial.Degree 𝔽₂-ring _≟_ hiding (module Domain)
open import Algebra.Polynomial.FieldQuotient 𝔽₂-ring _≟_ inverse

f : Poly
f = 1F ∷ 1F ∷ 1F ∷ []

f-degree : Degree f 2
f-degree = degree-at (λ ()) λ { (suc (suc (suc n))) _ → refl ; (suc (suc zero)) (s≤s (s≤s ())) ; (suc zero) (s≤s ()) }

f-irreducible : Irreducible f 1
f-irreducible = small-irreducible f-degree (s≤s z≤n) (from-yes (all? λ r → Relation.Nullary.Decidable.¬? (eval f r ≟ 0F)))
  where import Relation.Nullary.Decidable

open import Algebra.Polynomial.CanonicalQuotient 𝔽₂-ring _≟_ inverse f
open Field f-degree f-irreducible using (inverseₖ)

𝔽₄ = Elem f-degree

𝔽₄-field = isCommutativeRing f-degree

elements : List 𝔽₄
elements = (0F Vec.∷ 0F Vec.∷ Vec.[]) ∷ (0F Vec.∷ 1F Vec.∷ Vec.[]) ∷ (1F Vec.∷ 0F Vec.∷ Vec.[]) ∷ (1F Vec.∷ 1F Vec.∷ Vec.[]) ∷ []

complete : ∀ x → x ∈ elements
complete (0F Vec.∷ 0F Vec.∷ Vec.[]) = here refl
complete (0F Vec.∷ 1F Vec.∷ Vec.[]) = there (here refl)
complete (1F Vec.∷ 0F Vec.∷ Vec.[]) = there (there (here refl))
complete (1F Vec.∷ 1F Vec.∷ Vec.[]) = there (there (there (here refl)))

one≢zero : 1ₖ f-degree ≢ 0ₖ f-degree
one≢zero ()

open import Algebra.Polynomial.Irreducibility 𝔽₄-field (_≟ₖ_ f-degree) inverseₖ one≢zero elements complete
  using (irreducible-count)

quadratics : irreducible-count 2 ≡ 6
quadratics = refl
