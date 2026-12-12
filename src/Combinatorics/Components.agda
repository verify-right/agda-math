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
open import Data.Empty using (⊥; ⊥-elim)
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

all-elim : ∀ {k} (p : Fin k → Bool) → all p ≡ true → ∀ i → p i ≡ true
all-elim {suc k} p h F.zero = proj₁ (∧-true {p F.zero} h)
all-elim {suc k} p h (F.suc i) = all-elim (λ j → p (F.suc j)) (proj₂ (∧-true {p F.zero} h)) i

-- Extract a path before specializing the adjacency relation.
abstract
  conn-path : ∀ (C : Vec Bool m) → conn C ≡ true →
    ∀ x y → lookup C x ≡ true → lookup C y ≡ true →
    Star (Within.Adj C) x y
  conn-path C connC x y hx hy = Within.reach-path C {f = x} {g = y} reach-xy
    where
    P : Fin m → Bool
    P f = all (λ g → not (lookup C f ∧ lookup C g) ∨ reach C f g)
    row : (not (lookup C x ∧ lookup C y) ∨ reach C x y) ≡ true
    row = all-elim (λ g → not (lookup C x ∧ lookup C g) ∨ reach C x g)
      (all-elim P connC x) y
    pick : ∀ p q r → p ≡ true → q ≡ true → (not (p ∧ q) ∨ r) ≡ true → r ≡ true
    pick true true r _ _ h = h
    reach-xy : reach C x y ≡ true
    reach-xy = pick (lookup C x) (lookup C y) (reach C x y) hx hy row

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

------------------------------------------------------------------------
-- Sizes: |E| and |⋃E| split over the component and the rest.

open import Data.Nat.Base using (_+_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum to Σℕ; sum-cong-≋ to Σℕ-cong; ∑-distrib-+ to Σℕ-+)

ιℕ : Bool → ℕ
ιℕ true = 1
ιℕ false = 0

-- Number of edges.
size : Vec Bool m → ℕ
size E = Σℕ {m} (λ f → ιℕ (lookup E f))

-- The vertex v is covered by E.
cover : Vec Bool m → Fin n → Bool
cover E v = any (λ f → lookup E f ∧ V f v)

-- Number of covered vertices, |⋃E|.
usize : Vec Bool m → ℕ
usize E = Σℕ {n} (λ v → ιℕ (cover E v))

private
  comp-at : ∀ E e f → lookup (comp E e) f ≡ lookup E f ∧ reach E e f
  comp-at E e f = lookup∘tabulate (λ f → lookup E f ∧ reach E e f) f
  rest-at : ∀ E e f → lookup (rest E e) f ≡ lookup E f ∧ not (reach E e f)
  rest-at E e f = lookup∘tabulate (λ f → lookup E f ∧ not (reach E e f)) f

  ι-split : ∀ x r → ιℕ x ≡ ιℕ (x ∧ r) + ιℕ (x ∧ not r)
  ι-split true true = refl
  ι-split true false = refl
  ι-split false r = refl

  any-∨ : ∀ {k} (p q : Fin k → Bool) → any (λ i → p i ∨ q i) ≡ any p ∨ any q
  any-∨ {zero} p q = refl
  any-∨ {suc k} p q rewrite any-∨ (λ i → p (F.suc i)) (λ i → q (F.suc i)) = shuffle (p F.zero) (q F.zero) (any (λ i → p (F.suc i))) (any (λ i → q (F.suc i)))
    where
    shuffle : ∀ a b c d → (a ∨ b) ∨ (c ∨ d) ≡ (a ∨ c) ∨ (b ∨ d)
    shuffle true b c d = refl
    shuffle false true c d = sym (Data.Bool.Properties.∨-zeroʳ c)
      where import Data.Bool.Properties
    shuffle false false c d = refl

  ι-∨ : ∀ x y → (x ∧ y) ≡ false → ιℕ (x ∨ y) ≡ ιℕ x + ιℕ y
  ι-∨ true false _ = refl
  ι-∨ false y _ = refl

size-split : ∀ E e → size E ≡ size (comp E e) + size (rest E e)
size-split E e = trans (Σℕ-cong {m} (λ f → trans (ι-split (lookup E f) (reach E e f))
    (sym (cong₂ _+_ (cong ιℕ (comp-at E e f)) (cong ιℕ (rest-at E e f))))))
  (Σℕ-+ {m} (λ f → ιℕ (lookup (comp E e) f)) (λ f → ιℕ (lookup (rest E e) f)))

size-root : ∀ E e → lookup E e ≡ true → 1 ≤ size (comp E e)
size-root E e inE = NP.≤-trans (NP.≤-reflexive (cong ιℕ (sym (root E e inE)))) (term (λ f → ιℕ (lookup (comp E e) f)) e)
  where
  term : ∀ {k} (g : Fin k → ℕ) i → g i ≤ Σℕ {k} g
  term g F.zero = NP.m≤m+n _ _
  term g (F.suc i) = NP.≤-trans (term (λ j → g (F.suc j)) i) (NP.m≤n+m _ _)

-- A vertex is covered by E iff by the component or by the rest, never both.
module _ (E : Vec Bool m) (e : Fin m) where
  private
    C = comp E e
    D = rest E e
    union-at : ∀ f → lookup E f ≡ lookup C f ∨ lookup D f
    union-at f = sym (trans (sym (lookup∘tabulate (λ f → lookup C f ∨ lookup D f) f)) (cong (λ X → lookup X f) (rebuild E e)))

  cover-union : ∀ v → cover E v ≡ cover C v ∨ cover D v
  cover-union v = trans (any-cong (λ f → trans (cong (_∧ V f v) (union-at f)) (∧-distribʳ-∨ (V f v) (lookup C f) (lookup D f))))
    (any-∨ (λ f → lookup C f ∧ V f v) (λ f → lookup D f ∧ V f v))
    where open import Data.Bool.Properties using (∧-distribʳ-∨)

  cover-disjoint : ∀ v → (cover C v ∧ cover D v) ≡ false
  cover-disjoint v with cover C v in hc | cover D v in hd
  ... | false | _ = refl
  ... | true | false = refl
  ... | true | true = ⊥-elim (clash (trans (sym (any-intro (λ w → V f w ∧ V g w) v (cong₂ _∧_ vf vg))) (separated E e f g cf dg)))
    where
    wf = any-witness (λ f → lookup C f ∧ V f v) hc
    wg = any-witness (λ g → lookup D g ∧ V g v) hd
    f = proj₁ wf
    g = proj₁ wg
    cf : lookup C f ≡ true
    cf = proj₁ (∧-true (proj₂ wf))
    vf : V f v ≡ true
    vf = proj₂ (∧-true (proj₂ wf))
    dg : lookup D g ≡ true
    dg = proj₁ (∧-true (proj₂ wg))
    vg : V g v ≡ true
    vg = proj₂ (∧-true (proj₂ wg))
    clash : true ≡ false → ⊥
    clash ()

  -- ι(p ∧ cover E v) = ι(p ∧ cover C v) + ι(p ∧ cover D v).
  cover-split : ∀ p v → ιℕ (p ∧ cover E v) ≡ ιℕ (p ∧ cover C v) + ιℕ (p ∧ cover D v)
  cover-split false v = refl
  cover-split true v = trans (cong ιℕ (cover-union v)) (ι-∨ (cover C v) (cover D v) (cover-disjoint v))

usize-split : ∀ E e → usize E ≡ usize (comp E e) + usize (rest E e)
usize-split E e = trans (Σℕ-cong {n} (λ v → cover-split E e true v)) (Σℕ-+ {n} (λ v → ιℕ (cover (comp E e) v)) (λ v → ιℕ (cover (rest E e) v)))
