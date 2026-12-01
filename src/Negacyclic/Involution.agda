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

conjugate-involutive : ∀ {n} (xs : Vec Carrier n) → conjugate (conjugate xs) ≈ᵖ xs
conjugate-involutive [] ()
conjugate-involutive (x ∷ xs) zero = refl
conjugate-involutive (x ∷ xs) (suc i) =
  trans (E.subst (λ z → z ≈ lookup xs i) (E.sym (lookup∘tabulate _ i))
    (-‿cong (E.subst (λ z → z ≈ - lookup xs i) (E.sym (lookup∘tabulate _ (opposite i)))
      (E.subst (λ j → - lookup xs j ≈ - lookup xs i) (E.sym (FP.opposite-involutive i)) refl))))
    (Group.⁻¹-involutive (lookup xs i))
