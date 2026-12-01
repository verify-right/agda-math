{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Negacyclic.Faithful {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; suc; _<ᵇ_) renaming (_+_ to _+ℕ_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Vec.Base using (Vec; _∷_; lookup)
import Data.Fin.Properties as F
import Data.Nat.Properties as N
import Data.Bool.Properties as B
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (refl to ≡-refl)
open import Function.Base using (_∘_)
open import Negacyclic.Matrix R nf nf-correct
open import Polynomial.Negacyclic R nf nf-correct using (at; _≈ᵖ_)
import Algebra.Properties.AbelianGroup +-abelianGroup as Group

at-lookup : ∀ {n} (b : Vec Carrier n) (i : Fin n) → at b (toℕ i) ≡ lookup b i
at-lookup (x ∷ xs) zero = ≡-refl
at-lookup (x ∷ xs) (suc i) = at-lookup xs i

first-column : ∀ {n} (b : Vec Carrier (suc n)) (i : Fin (suc n)) → matrix b i zero ≈ lookup b i
first-column {n} b i rewrite Equivalence.to B.T-≡ (N.<⇒<ᵇ (F.toℕ<n i))
  | Equivalence.to B.¬T-≡ (N.m+n≮n (toℕ i) (suc n) ∘ N.<ᵇ⇒< (toℕ i +ℕ suc n) (suc n))
  | at-lookup b i = trans (+-cong refl Group.ε⁻¹≈ε) (+-identityʳ (lookup b i))

injective : ∀ {n} (a b : Vec Carrier n) → (∀ i j → matrix a i j ≈ matrix b i j) → a ≈ᵖ b
injective {Data.Nat.Base.zero} a b h ()
injective {suc n} a b h i = trans (sym (first-column a i)) (trans (h i zero) (first-column b i))
