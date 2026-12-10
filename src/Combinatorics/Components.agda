{-# OPTIONS --safe --without-K #-}
-- Connected components of edge sets of a hypergraph.
--
-- Edges e < m have vertex sets V e ⊆ Fin n. In an edge set F (a Boolean
-- vector), two edges are adjacent when both lie in F and share a vertex.
-- The component of e in F is comp F e = {f ∈ F : f reachable from e}
-- (`Graph.Reachability`), and rest F e = F ∖ comp F e. Then
--   * F = comp F e ∪ rest F e                                  (`rebuild`);
--   * e ∈ comp F e when e ∈ F                                   (`root`);
--   * comp F e is connected: any two of its edges are joined by a path
--     inside comp F e                                           (`connected`);
--   * no edge of comp F e shares a vertex with an edge of rest F e
--     (`separated`).
-- These are the facts behind the rooted cluster inequality
-- (`Combinatorics.ClusterRooted`).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
module Combinatorics.Components {n m : ℕ} (V : Fin m → Fin n → Bool) where

open import Data.Nat.Base using (zero; suc)
import Data.Fin.Base as F
open import Data.Bool.Base using (true; false; _∧_; _∨_; not; T)
open import Data.Bool.Properties using (T?)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅_; _◅◅_) renaming (ε to done)
import Graph.Reachability

-- Some index satisfies p.
any : ∀ {k} → (Fin k → Bool) → Bool
any {zero} p = false
any {suc k} p = p F.zero ∨ any (λ i → p (F.suc i))

any-witness : ∀ {k} (p : Fin k → Bool) → any p ≡ true → ∃ λ i → p i ≡ true
any-witness {suc k} p e with p F.zero in ep
... | true = F.zero , ep
... | false = let i , pi = any-witness (λ i → p (F.suc i)) e in F.suc i , pi

any-intro : ∀ {k} (p : Fin k → Bool) i → p i ≡ true → any p ≡ true
any-intro p F.zero e rewrite e = refl
any-intro p (F.suc i) e with p F.zero
... | true = refl
... | false = any-intro (λ j → p (F.suc j)) i e

-- Every index satisfies p.
all : ∀ {k} → (Fin k → Bool) → Bool
all {zero} p = true
all {suc k} p = p F.zero ∧ all (λ i → p (F.suc i))

all-intro : ∀ {k} (p : Fin k → Bool) → (∀ i → p i ≡ true) → all p ≡ true
all-intro {zero} p h = refl
all-intro {suc k} p h rewrite h F.zero = all-intro (λ i → p (F.suc i)) (λ i → h (F.suc i))

-- Edges f and g share a vertex.
meets : Fin m → Fin m → Bool
meets f g = any (λ v → V f v ∧ V g v)

any-cong : ∀ {k} {p q : Fin k → Bool} → (∀ i → p i ≡ q i) → any p ≡ any q
any-cong {zero} h = refl
any-cong {suc k} h = cong₂ _∨_ (h F.zero) (any-cong (λ i → h (F.suc i)))

meets-sym : ∀ f g → meets f g ≡ meets g f
meets-sym f g = any-cong (λ v → ∧-comm (V f v) (V g v))
  where open import Data.Bool.Properties using (∧-comm)

module Within (E : Vec Bool m) where
  -- Adjacency inside the edge set E.
  Adj : Fin m → Fin m → Set
  Adj f g = T (lookup E f ∧ lookup E g ∧ meets f g)

  open Graph.Reachability Adj (λ f g → T? _) public using (reachable?)

  reach : Fin m → Fin m → Bool
  reach e f = does (reachable? e f)

  adj-sym : ∀ {f g} → Adj f g → Adj g f
  adj-sym {f} {g} a with lookup E f | lookup E g
  ... | true | true rewrite meets-sym g f = a

  reverse : ∀ {f g} → Star Adj f g → Star Adj g f
  reverse done = done
  reverse (a ◅ p) = reverse p ◅◅ (adj-sym a ◅ done)

  reach-true : ∀ {f g} → Star Adj f g → reach f g ≡ true
  reach-true {f} {g} p with reachable? f g
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p p)

  reach-path : ∀ {f g} → reach f g ≡ true → Star Adj f g
  reach-path {f} {g} e with reachable? f g
  ... | yes p = p
  reach-path () | no _

open Within using (reach)

comp rest : Vec Bool m → Fin m → Vec Bool m
comp E e = tabulate (λ f → lookup E f ∧ reach E e f)
rest E e = tabulate (λ f → lookup E f ∧ not (reach E e f))

join : Vec Bool m → Vec Bool m → Vec Bool m
join C D = tabulate (λ f → lookup C f ∨ lookup D f)

rebuild : ∀ E e → join (comp E e) (rest E e) ≡ E
rebuild E e = trans (tabulate-cong (λ f → trans (cong₂ _∨_ (lookup∘tabulate _ f) (lookup∘tabulate _ f)) (split (lookup E f) (reach E e f))))
  (tabulate∘lookup E)
  where
  split : ∀ x r → (x ∧ r) ∨ (x ∧ not r) ≡ x
  split true true = refl
  split true false = refl
  split false r = refl

root : ∀ E e → lookup E e ≡ true → lookup (comp E e) e ≡ true
root E e inE = trans (lookup∘tabulate _ e) (cong₂ _∧_ inE (Within.reach-true E done))

private
  ∧-true : ∀ {x y} → x ∧ y ≡ true → x ≡ true × y ≡ true
  ∧-true {true} {true} _ = refl , refl

  T-from : ∀ {b} → b ≡ true → T b
  T-from refl = tt

  T-to : ∀ {b} → T b → b ≡ true
  T-to {true} _ = refl

  comp-mem : ∀ E e f → lookup (comp E e) f ≡ true → lookup E f ≡ true × reach E e f ≡ true
  comp-mem E e f h = ∧-true (trans (sym (lookup∘tabulate _ f)) h)

  rest-mem : ∀ E e g → lookup (rest E e) g ≡ true → lookup E g ≡ true × reach E e g ≡ false
  rest-mem E e g h = let inE , nr = ∧-true (trans (sym (lookup∘tabulate _ g)) h) in inE , not-true nr
    where
    not-true : ∀ {r} → not r ≡ true → r ≡ false
    not-true {false} _ = refl

-- Edges of the component and of the rest share no vertex.
separated : ∀ E e f g → lookup (comp E e) f ≡ true → lookup (rest E e) g ≡ true → meets f g ≡ false
separated E e f g hf hg with meets f g in mfg
... | false = refl
... | true = ⊥-elim (absurd (trans (sym (Within.reach-true E (Within.reach-path E (proj₂ (comp-mem E e f hf)) ◅◅ (adj ◅ done)))) (proj₂ (rest-mem E e g hg))))
  where
  absurd : true ≡ false → _
  absurd ()
  adj : Within.Adj E f g
  adj = T-from (trans (cong₂ (λ x y → x ∧ y ∧ meets f g) (proj₁ (comp-mem E e f hf)) (proj₁ (rest-mem E e g hg))) mfg)

-- C is connected: any two of its edges are joined inside C.
conn : Vec Bool m → Bool
conn C = all (λ f → all (λ g → not (lookup C f ∧ lookup C g) ∨ reach C f g))

private
  module Lift (E : Vec Bool m) (e : Fin m) where
    C = comp E e

    lift : ∀ {x y} → reach E e x ≡ true → Star (Within.Adj E) x y → Star (Within.Adj C) x y
    lift rx done = done
    lift {x} rx (_◅_ {j = z} a p) = adjC ◅ lift rz p
      where
      parts : lookup E x ≡ true × (lookup E z ∧ meets x z) ≡ true
      parts = ∧-true (T-to a)
      inx : lookup E x ≡ true
      inx = proj₁ parts
      parts′ : lookup E z ≡ true × meets x z ≡ true
      parts′ = ∧-true (proj₂ parts)
      inz : lookup E z ≡ true
      inz = proj₁ parts′
      mxz : meets x z ≡ true
      mxz = proj₂ parts′
      rz : reach E e z ≡ true
      rz = Within.reach-true E (Within.reach-path E rx ◅◅ (a ◅ done))
      adjC : Within.Adj C x z
      adjC = T-from (trans (cong₂ (λ u v → u ∧ v ∧ meets x z) (lookup∘tabulate (λ f → lookup E f ∧ reach E e f) x) (lookup∘tabulate (λ f → lookup E f ∧ reach E e f) z))
        (trans (cong₂ (λ u v → u ∧ v ∧ meets x z) (cong₂ _∧_ inx rx) (cong₂ _∧_ inz rz)) mxz))

    from-root : ∀ f → lookup C f ≡ true → Star (Within.Adj C) e f
    from-root f hf = lift (Within.reach-true E done) (Within.reach-path E (proj₂ (comp-mem E e f hf)))

connected : ∀ E e → conn (comp E e) ≡ true
connected E e = all-intro _ (λ f → all-intro _ (λ g → pair f g))
  where
  open Lift E e
  pair : ∀ f g → not (lookup C f ∧ lookup C g) ∨ reach C f g ≡ true
  pair f g with lookup C f in hf | lookup C g in hg
  ... | false | _ = refl
  ... | true | false = refl
  ... | true | true = Within.reach-true C (Within.reverse C (from-root f hf) ◅◅ from-root g hg)
