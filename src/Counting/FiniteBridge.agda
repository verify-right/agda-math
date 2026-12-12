{-# OPTIONS --safe --without-K #-}
-- From enumerations to agda-probability finite setoids.
--
-- An enumeration E : Fin M ↔ X (`Counting.Finite.Finite`) together with
-- decidable equality on X gives a finite setoid on X with propositional
-- equality (`Probability.Finite.Finite`), listing to E 0, …, to E (M − 1)
-- (`finite-setoid`, by `Probability.Finite.transport` from `fin M`).
-- Sums agree: Σ_{i<M} g(to E i) is the setoid sum of g (`sum-agrees`), so
-- counts of decidable predicates agree (`count-agrees`). This lets counts
-- proved in agda-math (`LinearAlgebra.SpanCount`, `IndependentCount`,
-- `SolutionCount`) be restated over `Probability.Finite`.
module Counting.FiniteBridge where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using (map)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (does)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong)
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum)
open import Counting.Finite as CF using (size; to; from; strictlyInverseˡ; strictlyInverseʳ; count; indicator)
import Probability.Finite as PF
open import Probability.FixedWeight using (total)
open import Probability.ListTotals using (total-map)

finite-setoid : ∀ {X} → CF.Finite X → DecidableEquality X → PF.Finite (P.setoid X)
finite-setoid E _≟_ = PF.transport (PF.fin (size E)) _≟_ (to E) (from E)
  (λ {x} {y} e → trans (cong (from E) e) (strictlyInverseʳ E x))
  (λ {x} {y} e → trans (sym (strictlyInverseˡ E y)) (cong (to E) e))

private
  total-fin : ∀ n (h : Fin n → ℕ) → total h (PF.Finite.elements (PF.fin n)) ≡ sum h
  total-fin zero h = refl
  total-fin (suc n) h = cong (h F.zero +_) (trans (total-map h F.suc (PF.Finite.elements (PF.fin n))) (total-fin n (λ i → h (F.suc i))))

sum-agrees : ∀ {X} (E : CF.Finite X) (_≟_ : DecidableEquality X) (g : X → ℕ) →
  sum (λ i → g (to E i)) ≡ PF.Finite.sum (finite-setoid E _≟_) g
sum-agrees E _≟_ g = sym (trans (total-map g (to E) (PF.Finite.elements (PF.fin (size E)))) (total-fin (size E) (λ i → g (to E i))))

count-agrees : ∀ {X} (E : CF.Finite X) (_≟_ : DecidableEquality X) {p} {Q : Pred X p} (Q? : Decidable Q) →
  count E Q? ≡ PF.Finite.sum (finite-setoid E _≟_) (λ x → indicator (does (Q? x)))
count-agrees E _≟_ Q? = sum-agrees E _≟_ (λ x → indicator (does (Q? x)))
