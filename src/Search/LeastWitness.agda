------------------------------------------------------------------------
-- Certified bounded search for least witnesses
--
-- For a decidable predicate P on ℕ and a bound n, `search` returns either
-- the least k < n with P k, together with proofs that P fails below k
-- (`Least`), or a proof that P fails everywhere below n.  The result is
-- a certificate: a caller can trust minimality without re-running the
-- search.  Uniqueness: two least witnesses are equal (`least-unique`).
--
-- Reference: the bounded μ-operator of primitive recursive functions
-- (S. C. Kleene, "Introduction to Metamathematics", 1952, §45).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Search.LeastWitness where

open import Level using (Level)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

record Least {p} (P : Pred ℕ p) (k : ℕ) : Set p where
  field
    holds : P k
    below : ∀ {j} → j < k → ¬ P j

least-unique : ∀ {p} {P : Pred ℕ p} {k l} → Least P k → Least P l → k ≡ l
least-unique {k = k} {l} K L with ℕP.<-cmp k l
... | tri< k<l _ _ = ⊥-elim (Least.below L k<l (Least.holds K))
... | tri≈ _ k≡l _ = k≡l
... | tri> _ _ l<k = ⊥-elim (Least.below K l<k (Least.holds L))

search : ∀ {p} {P : Pred ℕ p} → Decidable P → ∀ n →
         (Σ[ k ∈ ℕ ] k < n × Least P k) ⊎ (∀ {j} → j < n → ¬ P j)
search P? zero    = inj₂ (λ ())
search {P = P} P? (suc n) with search P? n
... | inj₁ (k , k<n , L) = inj₁ (k , ℕP.m<n⇒m<1+n k<n , L)
... | inj₂ none with P? n
...   | yes pn = inj₁ (n , ℕP.n<1+n n , record { holds = pn ; below = none })
...   | no ¬pn = inj₂ λ j<1+n → case (ℕP.m<1+n⇒m<n∨m≡n j<1+n)
  where
  case : ∀ {j} → j < n ⊎ j ≡ n → ¬ P j
  case (inj₁ j<n)  = none j<n
  case (inj₂ refl) = ¬pn
