{-# OPTIONS --safe --without-K #-}
-- Three descriptions of reachability in a finite graph agree.
--
-- For r : Fin n → Fin n → Bool, the preorders containing r have a least one.
-- The reflexive-transitive closure `Star` is the least by its fold, and it is
-- decided by Graph.Reachability. The Boolean instance of Floyd–Warshall
-- (Matrix.Closure) is the least by `closure-isFree`. Uniqueness of the free
-- enriched category makes them equal (`closure≡reachable`), so Floyd–Warshall
-- decides `Star` (`closure⇒star`, `star⇒closure`); no walk is inspected.
open import Data.Bool.Base using (Bool; true; false; T; _∨_; _∧_)
open import Data.Fin.Base using (Fin)
module Graph.ReachabilityClosure {n} (r : Fin n → Fin n → Bool) where

open import Data.Bool.Properties using (T?; ∨-zeroʳ)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_; fold)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (isYes)
open import Relation.Nullary.Decidable using (toWitness; fromWitness)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Matrix.Preorder using (truth; IsPreorder; enriched⇒preorder; preorder⇒enriched; implies; implied)
open import Matrix.EnrichedCategory truth using (IsFree; unique; _⊑_)
open import Matrix.Closure truth ∨-zeroʳ using (closure; closure-isFree)

Edge : Fin n → Fin n → Set
Edge i j = T (r i j)

open import Graph.Reachability Edge (λ i j → T? (r i j)) using (reachable?)

reachable : Fin n → Fin n → Bool
reachable i j = isYes (reachable? i j)

private
  star⇒reachable : ∀ {i j} → Star Edge i j → T (reachable i j)
  star⇒reachable = fromWitness {a? = reachable? _ _}

  reachable⇒star : ∀ {i j} → T (reachable i j) → Star Edge i j
  reachable⇒star = toWitness {a? = reachable? _ _}

-- Star is the least preorder above r.
reachable-isFree : IsFree r reachable
reachable-isFree = record
  { enriched = preorder⇒enriched ((λ i → star⇒reachable ε) , (λ i k j p q → star⇒reachable (reachable⇒star p ◅◅ reachable⇒star q)))
  ; unit = λ i j → implied (r i j) (reachable i j) (λ e → star⇒reachable (e ◅ ε))
  ; least = λ {D} cat below i j → implied (reachable i j) (D i j) (λ p →
      let loop , trans = enriched⇒preorder cat in
      fold (λ i j → T (D i j)) (λ {i} {k} {j} e → trans i k j (implies (r i k) (D i k) (below i k) e)) (λ {i} → loop i) (reachable⇒star p)) }

closure≡reachable : ∀ i j → closure r i j ≡ reachable i j
closure≡reachable = unique (closure-isFree r) reachable-isFree

closure⇒star : ∀ {i j} → T (closure r i j) → Star Edge i j
closure⇒star {i} {j} t = reachable⇒star (subst T (closure≡reachable i j) t)

star⇒closure : ∀ {i j} → Star Edge i j → T (closure r i j)
star⇒closure {i} {j} s = subst T (sym (closure≡reachable i j)) (star⇒reachable s)
