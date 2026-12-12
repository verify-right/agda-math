{-# OPTIONS --safe --without-K #-}
-- The span and independent-tuple counts over `Probability.Finite`.
--
-- `LinearAlgebra.SpanCount.span-count` and
-- `LinearAlgebra.IndependentCount.independent-count`, restated as sums over
-- the agda-probability finite setoid of vectors in F_q^d (and of tuples of
-- such vectors), through `Counting.FiniteBridge.count-agrees`. These are
-- the forms to migrate into the agda-probability counting framework.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SpanCountSetoid {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_^_)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (trans; sym)
import Probability.Finite as PF
open import Counting.Finite using (vectors; indicator)
open import Counting.FiniteVec using (vecs)
open import Counting.FiniteBridge using (finite-setoid; count-agrees)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Row)
open import LinearAlgebra.BasisExtension isField _≟_ inverse nontrivial using (Independent)
open import LinearAlgebra.SpanCount isField inverse nontrivial using (in-span-dec; span-count)
open import LinearAlgebra.IndependentCount isField inverse nontrivial using (independent?; fam; falling; independent-count)

-- F_q^d and k-tuples of its vectors as agda-probability finite setoids.
space : ∀ d → PF.Finite (Relation.Binary.PropositionalEquality.setoid (Vec (Fin q) d))
space d = finite-setoid (vectors q d) (≡-dec _≟_)
  where import Relation.Binary.PropositionalEquality

tuples : ∀ d k → PF.Finite (Relation.Binary.PropositionalEquality.setoid (Vec (Vec (Fin q) d) k))
tuples d k = finite-setoid (vecs (vectors q d) k) (≡-dec (≡-dec _≟_))
  where import Relation.Binary.PropositionalEquality

span-sum : ∀ {r d} (v : Fin r → Row d) → Independent v →
  PF.Finite.sum (space d) (λ w → indicator (does (in-span-dec v (lookup w)))) ≡ q ^ r
span-sum {d = d} v indep = trans (sym (count-agrees (vectors q d) (≡-dec _≟_) (λ w → in-span-dec v (lookup w)))) (span-count v indep)

independent-sum : ∀ d k →
  PF.Finite.sum (tuples d k) (λ T → indicator (does (independent? (fam d T)))) ≡ falling d k
independent-sum d k = trans (sym (count-agrees (vecs (vectors q d) k) (≡-dec (≡-dec _≟_)) (λ T → independent? (fam d T)))) (independent-count d k)
