{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Negacyclic.Involution {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base as F using (Fin; zero; suc; opposite)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
import Relation.Binary.PropositionalEquality as E
open import Polynomial.Vector semiring using (_≈ᵖ_)
import Algebra.Properties.AbelianGroup +-abelianGroup as Group

-- X⁻¹ = −Xⁿ⁻¹; the constant coefficient is fixed.
conjugate : ∀ {n} → Vec Carrier n → Vec Carrier n
conjugate [] = []
conjugate (x ∷ xs) = x ∷ tabulate (λ i → - lookup xs (opposite i))

≡⇒≈ : ∀ {x y} → x E.≡ y → x ≈ y
≡⇒≈ E.refl = refl

conjugate-tail : ∀ {n} (x : Carrier) (xs : Vec Carrier n) (i : Fin n) →
  lookup (conjugate (x ∷ xs)) (suc i) ≈ - lookup xs (opposite i)
conjugate-tail x xs i = ≡⇒≈ (lookup∘tabulate _ i)

conjugate-involutive : ∀ {n} (xs : Vec Carrier n) → conjugate (conjugate xs) ≈ᵖ xs
conjugate-involutive [] ()
conjugate-involutive (x ∷ xs) zero = refl
conjugate-involutive (x ∷ xs) (suc i) =
  trans (conjugate-tail x (tabulate (λ j → - lookup xs (opposite j))) i)
    (trans (-‿cong (≡⇒≈ (lookup∘tabulate _ (opposite i))))
      (trans (-‿cong (-‿cong (≡⇒≈ (E.cong (lookup xs) (FP.opposite-involutive i)))))
        (Group.⁻¹-involutive (lookup xs i))))

conjugate-cong : ∀ {n} (xs ys : Vec Carrier n) → xs ≈ᵖ ys → conjugate xs ≈ᵖ conjugate ys
conjugate-cong [] [] h ()
conjugate-cong (x ∷ xs) (y ∷ ys) h F.zero = h F.zero
conjugate-cong (x ∷ xs) (y ∷ ys) h (suc i) =
  E.subst (λ z → z ≈ lookup (tabulate (λ j → - lookup ys (opposite j))) i)
    (E.sym (lookup∘tabulate _ i))
    (E.subst (λ z → - lookup xs (opposite i) ≈ z)
      (E.sym (lookup∘tabulate _ i)) (-‿cong (h (suc (opposite i)))))

conjugate-injective : ∀ {n} (xs ys : Vec Carrier n) → conjugate xs ≈ᵖ conjugate ys → xs ≈ᵖ ys
conjugate-injective xs ys h i =
  trans (sym (conjugate-involutive xs i))
    (trans (conjugate-cong (conjugate xs) (conjugate ys) h i) (conjugate-involutive ys i))

