{-# OPTIONS --safe --without-K #-}
-- Connected edge sets of a cycle are arcs.
--
-- The cycle on n ≥ 3 vertices has edges eᵢ = {i, i + 1 mod n}. Let C be a
-- connected set of s edges, 1 ≤ s < n (connected in the sense of
-- `Combinatorics.Components.conn`). Some edge g is missing from C; cut the
-- cycle there and use the coordinate d(i) = i − (g + 1) mod n, which maps
-- the other edges onto 0, …, n − 2 in path order. Adjacent edges of C
-- (sharing a vertex) have coordinates differing by at most 1, so along a
-- path inside C every intermediate coordinate occurs (a discrete
-- intermediate-value argument): the coordinates of C form an interval, and
-- C is the arc of s consecutive edges starting at its first edge
-- (`connected-arc`). An arc of s < n edges covers s + 1 vertices
-- (`arc-cover`). Hence the cluster weights of the cycle satisfy
--   D_s ≤ n·q(s + 1)  (1 ≤ s < n),     D_n ≤ q(n)  (`Combinatorics.CycleClusters`),
-- the bound needed by the cluster expansion (`Combinatorics.ClusterRooted`);
-- equality holds (checked on the 4-cycle in `CycleClustersExample`).
-- Source: HQC seed-free report §4 and HQC hypergraph-counting note §1
--   (derived proof plan); elementary.
open import Data.Nat.Base using (ℕ; suc)
module Combinatorics.CycleArcs (n₂ : ℕ) where

open import Data.Nat.Base as ℕ using (zero; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s; _%_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m%n<n; m<n⇒m%n≡m; %-distribˡ-+; m%n%n≡m%n; [m+n]%n≡m%n)
open import Data.Fin.Base as F using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ-injective; toℕ<n)
open import Relation.Binary.PropositionalEquality

-- n = n₂ + 3.
n : ℕ
n = suc (suc (suc n₂))

instance
  n-nonzero : NonZero n
  n-nonzero = _

-- x + c mod n.
add : ℕ → Fin n → Fin n
add c x = fromℕ< (m%n<n (toℕ x + c) n)

add-toℕ : ∀ c x → toℕ (add c x) ≡ (toℕ x + c) % n
add-toℕ c x = toℕ-fromℕ< (m%n<n (toℕ x + c) n)

add-add : ∀ a b x → add a (add b x) ≡ add (b + a) x
add-add a b x = toℕ-injective (begin
  toℕ (add a (add b x))                ≡⟨ add-toℕ a (add b x) ⟩
  (toℕ (add b x) + a) % n              ≡⟨ cong (λ t → (t + a) % n) (add-toℕ b x) ⟩
  ((toℕ x + b) % n + a) % n            ≡⟨ shuffle (toℕ x + b) a ⟩
  (toℕ x + b + a) % n                   ≡⟨ cong (_% n) (NP.+-assoc (toℕ x) b a) ⟩
  (toℕ x + (b + a)) % n                 ≡⟨ sym (add-toℕ (b + a) x) ⟩
  toℕ (add (b + a) x) ∎)
  where
  open ≡-Reasoning
  -- (m % n + a) % n = (m + a) % n.
  shuffle : ∀ m a → (m % n + a) % n ≡ (m + a) % n
  shuffle m a = trans (%-distribˡ-+ (m % n) a n) (trans (cong (λ t → (t + a % n) % n) (m%n%n≡m%n m n)) (sym (%-distribˡ-+ m a n)))

add-n : ∀ x → add n x ≡ x
add-n x = toℕ-injective (trans (add-toℕ n x) (trans ([m+n]%n≡m%n (toℕ x) n) (m<n⇒m%n≡m (toℕ<n x))))

add-0 : ∀ x → add 0 x ≡ x
add-0 x = toℕ-injective (trans (add-toℕ 0 x) (trans (cong (_% n) (NP.+-identityʳ (toℕ x))) (m<n⇒m%n≡m (toℕ<n x))))

next : Fin n → Fin n
next = add 1

------------------------------------------------------------------------
-- Cut coordinates at a missing edge g.

module Cut (g : Fin n) where
  private
    shift : ℕ
    shift = n ∸ suc (toℕ g)
    shift+ : suc (toℕ g) + shift ≡ n
    shift+ = NP.m+[n∸m]≡n (toℕ<n g)

  -- d(i) = i − (g + 1) mod n, and its inverse k ↦ k + g + 1.
  d : Fin n → Fin n
  d = add shift

  e : Fin n → Fin n
  e = add (suc (toℕ g))

  e-d : ∀ i → e (d i) ≡ i
  e-d i = trans (add-add (suc (toℕ g)) shift i) (trans (cong (λ c → add c i) (trans (NP.+-comm shift (suc (toℕ g))) shift+)) (add-n i))

  d-e : ∀ k → d (e k) ≡ k
  d-e k = trans (add-add shift (suc (toℕ g)) k) (trans (cong (λ c → add c k) shift+) (add-n k))

  d-injective : ∀ {i j} → d i ≡ d j → i ≡ j
  d-injective {i} {j} h = trans (sym (e-d i)) (trans (cong e h) (e-d j))

  -- The missing edge sits at the end: d(g) = n − 1.
  d-g : toℕ (d g) ≡ n ∸ 1
  d-g = trans (add-toℕ shift g) (trans (cong (_% n) (cong ℕ.pred shift+)) (m<n⇒m%n≡m (NP.≤-refl {n})))

------------------------------------------------------------------------
-- The cycle hypergraph.

open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; T)
open import Relation.Nullary using (does; yes; no)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Vec.Base

_≐_ : Fin n → Fin n → Bool
x ≐ y = does (x ≟ y)

V : Fin n → Fin n → Bool
V i v = (v ≐ i) ∨ (v ≐ next i)

import Combinatorics.Components as Comp
open Comp V using (meets; any-witness)

next-injective : ∀ {i j} → next i ≡ next j → i ≡ j
next-injective {i} {j} h = trans (sym (back i)) (trans (cong (add (n ∸ 1)) h) (back j))
  where
  back : ∀ x → add (n ∸ 1) (next x) ≡ x
  back x = trans (add-add (n ∸ 1) 1 x) (add-n x)

private
  ∧-true : ∀ {x y} → x ∧ y ≡ true → x ≡ true × y ≡ true
  ∧-true {true} {true} _ = refl , refl

  or-cases : ∀ {x y} → x ∨ y ≡ true → x ≡ true ⊎ y ≡ true
  or-cases {true} _ = inj₁ refl
  or-cases {false} h = inj₂ h

  does-sound : ∀ {a b : Fin n} → (a ≐ b) ≡ true → a ≡ b
  does-sound {a} {b} h with a ≟ b
  ... | yes p = p
  does-sound () | no _

-- Edges that share a vertex are equal or consecutive.
meets-step : ∀ i j → meets i j ≡ true → i ≡ j ⊎ (j ≡ next i ⊎ i ≡ next j)
meets-step i j h = cases (proj₁ w) (proj₁ (∧-true {V i (proj₁ w)} {V j (proj₁ w)} (proj₂ w))) (proj₂ (∧-true {V i (proj₁ w)} {V j (proj₁ w)} (proj₂ w)))
  where
  w = any-witness (λ v → V i v ∧ V j v) h
  cases : ∀ v → V i v ≡ true → V j v ≡ true → i ≡ j ⊎ (j ≡ next i ⊎ i ≡ next j)
  cases v vi vj with or-cases {v ≐ i} {v ≐ next i} vi | or-cases {v ≐ j} {v ≐ next j} vj
  ... | inj₁ a | inj₁ b = inj₁ (trans (sym (does-sound {v} {i} a)) (does-sound {v} {j} b))
  ... | inj₁ a | inj₂ b = inj₂ (inj₂ (trans (sym (does-sound {v} {i} a)) (does-sound {v} {next j} b)))
  ... | inj₂ a | inj₁ b = inj₂ (inj₁ (trans (sym (does-sound {v} {j} b)) (does-sound {v} {next i} a)))
  ... | inj₂ a | inj₂ b = inj₁ (next-injective (trans (sym (does-sound {v} {next i} a)) (does-sound {v} {next j} b)))

module CutStep (g : Fin n) where
  open Cut g

  c : Fin n → ℕ
  c i = toℕ (d i)

  -- d (next i) = next (d i).
  d-next : ∀ i → d (next i) ≡ next (d i)
  d-next i = trans (add-add _ 1 i) (trans (cong (λ t → add t i) (NP.+-comm 1 _)) (sym (add-add 1 _ i)))

  -- Away from g, next increases the coordinate by one.
  c-next : ∀ i → i ≢ g → c (next i) ≡ suc (c i)
  c-next i i≢g = trans (cong toℕ (d-next i)) (trans (add-toℕ 1 (d i)) (trans (cong (_% n) (NP.+-comm (c i) 1)) (m<n⇒m%n≡m small)))
    where
    open import Relation.Binary.PropositionalEquality using (_≢_)
    below : c i ≢ n ∸ 1
    below h = i≢g (d-injective (toℕ-injective (trans h (sym d-g))))
    small : suc (c i) < n
    small = s≤s (NP.≤∧≢⇒< (NP.≤-pred (toℕ<n (d i))) below)

  -- Adjacent edges other than g: the coordinate rises by at most one.
  c-adjacent : ∀ i j → i ≢ g → j ≢ g → meets i j ≡ true → c j ≤ suc (c i)
  c-adjacent i j i≢g j≢g h with meets-step i j h
  ... | inj₁ refl = NP.n≤1+n (c i)
  ... | inj₂ (inj₁ refl) = NP.≤-reflexive (c-next i i≢g)
  ... | inj₂ (inj₂ refl) = NP.≤-trans (NP.n≤1+n (c j)) (NP.≤-trans (NP.≤-reflexive (sym (c-next j j≢g))) (NP.n≤1+n _))

  open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅_) renaming (ε to done)

  module Inside (C : Data.Vec.Base.Vec Bool n) (g∉C : Data.Vec.Base.lookup C g ≡ false) where
    open Comp.Within V C using (Adj)
    open import Data.Vec.Base using (lookup)

    member-≢g : ∀ {x} → lookup C x ≡ true → x ≢ g
    member-≢g {x} h refl = true≢false (trans (sym h) g∉C)
      where
      true≢false : true ≢ false
      true≢false ()

    adj-parts : ∀ {x z} → Adj x z → lookup C x ≡ true × lookup C z ≡ true × meets x z ≡ true
    adj-parts {x} {z} a with ∧-true {lookup C x} {lookup C z ∧ meets x z} (T-to a)
      where
      T-to : ∀ {b} → T b → b ≡ true
      T-to {true} _ = refl
    ... | hx , rest = hx , ∧-true {lookup C z} {meets x z} rest

    -- Along a path inside C every coordinate between the ends occurs.
    ivt : ∀ {x y} → Star Adj x y → lookup C x ≡ true → ∀ k → c x ≤ k → k ≤ c y →
      ∃ λ i → lookup C i ≡ true × c i ≡ k
    ivt {x} done hx k lo hi = x , hx , NP.≤-antisym lo hi
    ivt {x} (_◅_ {j = z} a p) hx k lo hi with k NP.≟ c x
    ... | yes refl = x , hx , refl
    ... | no k≢ = ivt p hz k (NP.≤-trans (c-adjacent x z (member-≢g hx) (member-≢g hz) mxz) (NP.≤∧≢⇒< lo (λ e → k≢ (sym e)))) hi
      where
      parts = adj-parts a
      hz = proj₁ (proj₂ parts)
      mxz = proj₂ (proj₂ parts)

------------------------------------------------------------------------
-- Finite search helpers.

open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open Comp V using (all; conn; size; ιℕ; any; any-intro; usize; cover)

all-elim : ∀ {k} (p : Fin k → Bool) → all p ≡ true → ∀ i → p i ≡ true
all-elim {suc k} p h F.zero = proj₁ (∧-true {p F.zero} h)
all-elim {suc k} p h (F.suc i) = all-elim (λ j → p (F.suc j)) (proj₂ (∧-true {p F.zero} h)) i

-- Among the indices with P, one minimizes f, and one maximizes f.
argmin : ∀ {k} (P : Fin k → Bool) (f : Fin k → ℕ) → ∀ i₀ → P i₀ ≡ true →
  ∃ λ a → P a ≡ true × (∀ i → P i ≡ true → f a ≤ f i)
argmin {suc k} P f i₀ h with P F.zero in p0
argmin {suc k} P f F.zero h | false = ⊥-elim (bool (trans (sym h) p0))
  where bool : true ≡ false → ⊥
        bool ()
argmin {suc k} P f (F.suc i₀) h | false with argmin (λ i → P (F.suc i)) (λ i → f (F.suc i)) i₀ h
... | a , pa , best = F.suc a , pa , λ { F.zero pi → ⊥-elim (bool (trans (sym pi) p0)) ; (F.suc i) pi → best i pi }
  where bool : true ≡ false → ⊥
        bool ()
argmin {suc k} P f i₀ h | true with Comp.any V (λ i → P (F.suc i)) in some
... | false = F.zero , p0 , λ { F.zero _ → NP.≤-refl ; (F.suc i) pi → ⊥-elim (bool (trans (sym (any-intro (λ j → P (F.suc j)) i pi)) some)) }
  where bool : true ≡ false → ⊥
        bool ()
... | true with Comp.any-witness V (λ i → P (F.suc i)) some
...   | j , pj with argmin (λ i → P (F.suc i)) (λ i → f (F.suc i)) j pj
...     | a , pa , best with f F.zero NP.≤? f (F.suc a)
...       | yes le = F.zero , p0 , λ { F.zero _ → NP.≤-refl ; (F.suc i) pi → NP.≤-trans le (best i pi) }
...       | no gt = F.suc a , pa , λ { F.zero _ → NP.<⇒≤ (NP.≰⇒> gt) ; (F.suc i) pi → best i pi }

argmax : ∀ {k} (P : Fin k → Bool) (f : Fin k → ℕ) → ∀ i₀ → P i₀ ≡ true →
  ∃ λ a → P a ≡ true × (∀ i → P i ≡ true → f i ≤ f a)
argmax {suc k} P f i₀ h with P F.zero in p0
argmax {suc k} P f F.zero h | false = ⊥-elim (bool (trans (sym h) p0))
  where bool : true ≡ false → ⊥
        bool ()
argmax {suc k} P f (F.suc i₀) h | false with argmax (λ i → P (F.suc i)) (λ i → f (F.suc i)) i₀ h
... | a , pa , best = F.suc a , pa , λ { F.zero pi → ⊥-elim (bool (trans (sym pi) p0)) ; (F.suc i) pi → best i pi }
  where bool : true ≡ false → ⊥
        bool ()
argmax {suc k} P f i₀ h | true with Comp.any V (λ i → P (F.suc i)) in some
... | false = F.zero , p0 , λ { F.zero _ → NP.≤-refl ; (F.suc i) pi → ⊥-elim (bool (trans (sym (any-intro (λ j → P (F.suc j)) i pi)) some)) }
  where bool : true ≡ false → ⊥
        bool ()
... | true with Comp.any-witness V (λ i → P (F.suc i)) some
...   | j , pj with argmax (λ i → P (F.suc i)) (λ i → f (F.suc i)) j pj
...     | a , pa , best with f (F.suc a) NP.≤? f F.zero
...       | yes le = F.zero , p0 , λ { F.zero _ → NP.≤-refl ; (F.suc i) pi → NP.≤-trans (best i pi) le }
...       | no gt = F.suc a , pa , λ { F.zero _ → NP.<⇒≤ (NP.≰⇒> gt) ; (F.suc i) pi → best i pi }

------------------------------------------------------------------------
-- Arcs.

open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum to Σℕ; sum-cong-≋ to Σℕ-cong; ∑-comm to Σℕ-comm)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)

-- i lies on the arc of t edges starting at a: i = a + k for some k < t.
arcM : Fin n → ℕ → Fin n → Bool
arcM a t i = any {t} (λ k → i ≐ add (toℕ k) a)

arc : Fin n → ℕ → Vec Bool n
arc a t = tabulate (arcM a t)

-- Recover k from a + k (k < n).
recover : ∀ a k → k < n → toℕ (add (n ∸ toℕ a) (add k a)) ≡ k
recover a k k<n = trans (cong toℕ (add-add (n ∸ toℕ a) k a)) (trans (add-toℕ (k + (n ∸ toℕ a)) a)
  (trans (cong (_% n) (arith (toℕ a) k (n ∸ toℕ a))) (trans (cong (λ t → (k + t) % n) (NP.m+[n∸m]≡n (NP.<⇒≤ (toℕ<n a))))
    (trans ([m+n]%n≡m%n k n) (m<n⇒m%n≡m k<n)))))
  where
  arith : ∀ a k t → a + (k + t) ≡ k + (a + t)
  arith a k t = trans (sym (NP.+-assoc a k t)) (trans (cong (_+ t) (NP.+-comm a k)) (NP.+-assoc k a t))

add-injective : ∀ a {k k′} → k < n → k′ < n → add k a ≡ add k′ a → k ≡ k′
add-injective a {k} {k′} lt lt′ h = trans (sym (recover a k lt)) (trans (cong (λ y → toℕ (add (n ∸ toℕ a) y)) h) (recover a k′ lt′))

private
  zeros : ∀ k → Σℕ {k} (λ _ → 0) ≡ 0
  zeros zero = refl
  zeros (suc k) = zeros k

  -- Σ_i [i = x] = 1.
  point : ∀ {k} (x : Fin k) → Σℕ {k} (λ i → ιℕ (does (i ≟ x))) ≡ 1
  point {suc k} F.zero = cong suc (trans (Σℕ-cong {k} (λ i → refl)) (zeros k))
  point {suc k} (F.suc x) = trans (Σℕ-cong {k} (λ i → cong ιℕ (suc-eq i x))) (point x)
    where
    suc-eq : ∀ {k} (i x : Fin k) → does (F.suc i ≟ F.suc x) ≡ does (i ≟ x)
    suc-eq i x with i ≟ x
    ... | yes _ = refl
    ... | no _ = refl

  -- ι(any p) = Σ ι(p k) when p holds at most once.
  any-count : ∀ {k} (p : Fin k → Bool) → (∀ i j → p i ≡ true → p j ≡ true → i ≡ j) → ιℕ (any p) ≡ Σℕ {k} (λ i → ιℕ (p i))
  any-count {zero} p u = refl
  any-count {suc k} p u with p F.zero in p0
  ... | true = sym (cong suc (trans (Σℕ-cong {k} (λ i → cong ιℕ (rest-false i))) (zeros k)))
    where
    rest-false : ∀ i → p (F.suc i) ≡ false
    rest-false i with p (F.suc i) in pi
    ... | false = refl
    ... | true with () ← u F.zero (F.suc i) p0 pi
  ... | false = any-count (λ i → p (F.suc i)) (λ i j a b → Data.Fin.Properties.suc-injective (u (F.suc i) (F.suc j) a b))
    where import Data.Fin.Properties

-- An arc of t ≤ n edges has t edges.
arc-size : ∀ a t → t ≤ n → size (arc a t) ≡ t
arc-size a t t≤n = begin
  Σℕ {n} (λ i → ιℕ (lookup (arc a t) i))
    ≡⟨ Σℕ-cong {n} (λ i → trans (cong ιℕ (lookup∘tabulate (arcM a t) i)) (any-count _ (unique i))) ⟩
  Σℕ {n} (λ i → Σℕ {t} (λ k → ιℕ (i ≐ add (toℕ k) a)))
    ≡⟨ Σℕ-comm {n} {t} (λ i k → ιℕ (i ≐ add (toℕ k) a)) ⟩
  Σℕ {t} (λ k → Σℕ {n} (λ i → ιℕ (i ≐ add (toℕ k) a)))
    ≡⟨ Σℕ-cong {t} (λ k → point (add (toℕ k) a)) ⟩
  Σℕ {t} (λ _ → 1)
    ≡⟨ ones t ⟩
  t ∎
  where
  open ≡-Reasoning
  ones : ∀ t → Σℕ {t} (λ _ → 1) ≡ t
  ones zero = refl
  ones (suc t) = cong suc (ones t)
  unique : ∀ i (k k′ : Fin t) → (i ≐ add (toℕ k) a) ≡ true → (i ≐ add (toℕ k′) a) ≡ true → k ≡ k′
  unique i k k′ h h′ = toℕ-injective (add-injective a (NP.<-≤-trans (toℕ<n k) t≤n) (NP.<-≤-trans (toℕ<n k′) t≤n)
    (trans (sym (does-sound {i} h)) (does-sound {i} h′)))

------------------------------------------------------------------------
-- Connected sets are arcs.

private
  any-false : ∀ {k} (p : Fin k → Bool) → any p ≡ false → ∀ i → p i ≡ false
  any-false p h i with p i in pi
  ... | false = refl
  ... | true with () ← trans (sym (any-intro p i pi)) h

  size-all : ∀ (C : Vec Bool n) → (∀ i → lookup C i ≡ true) → size C ≡ n
  size-all C h = trans (Σℕ-cong {n} (λ i → cong ιℕ (h i))) (ones n)
    where
    ones : ∀ t → Σℕ {t} (λ _ → 1) ≡ t
    ones zero = refl
    ones (suc t) = cong suc (ones t)

  size-none : ∀ (C : Vec Bool n) → (∀ i → lookup C i ≡ false) → size C ≡ 0
  size-none C h = trans (Σℕ-cong {n} (λ i → cong ιℕ (h i))) (zeros n)

  not-true : ∀ {b} → Data.Bool.Base.not b ≡ true → b ≡ false
  not-true {false} _ = refl

  missing : ∀ (C : Vec Bool n) → size C < n → ∃ λ g → lookup C g ≡ false
  missing C lt with any (λ i → Data.Bool.Base.not (lookup C i)) in h
  ... | true = let g , ng = Comp.any-witness V
                             (λ i → Data.Bool.Base.not (lookup C i)) h
               in g , not-true {lookup C g} ng
  ... | false = ⊥-elim (NP.<-irrefl
    (size-all C (λ i → notnot {lookup C i}
      (any-false (λ j → Data.Bool.Base.not (lookup C j)) h i))) lt)
    where
    notnot : ∀ {b} → Data.Bool.Base.not b ≡ false → b ≡ true
    notnot {true} _ = refl

  present : ∀ (C : Vec Bool n) → 1 ≤ size C → ∃ λ i → lookup C i ≡ true
  present C ge with any (lookup C) in h
  ... | true = Comp.any-witness V _ h
  ... | false = ⊥-elim (NP.<-irrefl refl (NP.≤-trans ge (NP.≤-reflexive (size-none C (any-false _ h)))))

  ≐-refl : ∀ x → (x ≐ x) ≡ true
  ≐-refl x with x ≟ x
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

-- Compare Boolean predicates without abstracting over computed expressions.
bool-ext : ∀ p q → (p ≡ true → q ≡ true) → (q ≡ true → p ≡ true) → p ≡ q
bool-ext false false _ _ = refl
bool-ext false true _ back = back refl
bool-ext true false forth _ = sym (forth refl)
bool-ext true true _ _ = refl

-- The geometric proof needs only the endpoints and a path between them.
-- In particular, it does not depend on conn or the reachability decision.
connected-arc-core : ∀ (C : Vec Bool n) s (g a b : Fin n) →
  lookup C g ≡ false → lookup C a ≡ true → lookup C b ≡ true →
  (∀ i → lookup C i ≡ true → CutStep.c g a ≤ CutStep.c g i) →
  (∀ i → lookup C i ≡ true → CutStep.c g i ≤ CutStep.c g b) →
  Star (Comp.Within.Adj V C) a b → size C ≡ s →
  ∃ λ a′ → C ≡ arc a′ s
connected-arc-core C s g a b g∉C ha hb min-bound max-bound pathAB sizeC =
  a , trans same (cong (arc a) t≡s)
  where
  open CutStep g
  open Inside C g∉C
  open Cut g using (d-injective)

  t : ℕ
  t = suc (c b ∸ c a)

  c-injective : ∀ i j → c i ≡ c j → i ≡ j
  c-injective i j h = d-injective {i} {j} (toℕ-injective h)

  commute : ∀ k x → Cut.d g (add k x) ≡ add k (Cut.d g x)
  commute k x = trans (add-add _ k x) (trans (cong (λ u → add u x) (NP.+-comm k _)) (sym (add-add k _ x)))

  c-add : ∀ k → c a + k < n → c (add k a) ≡ c a + k
  c-add k lt = trans (cong toℕ (commute k a)) (trans (add-toℕ k (Cut.d g a)) (m<n⇒m%n≡m lt))

  cb<n : c b < n
  cb<n = toℕ<n (Cut.d g b)

  ca≤cb : c a ≤ c b
  ca≤cb = min-bound b hb

  member-to-arc : ∀ i → lookup C i ≡ true → arcM a t i ≡ true
  member-to-arc i hi = any-intro (λ k′ → i ≐ add (toℕ k′) a) (F.fromℕ< k<t)
    (subst (λ y → (i ≐ y) ≡ true) on-arc (≐-refl i))
    where
    k : ℕ
    k = c i ∸ c a
    ci≤cb : c i ≤ c b
    ci≤cb = max-bound i hi
    ca≤ci : c a ≤ c i
    ca≤ci = min-bound i hi
    k<t : k < t
    k<t = s≤s (NP.∸-monoˡ-≤ (c a) ci≤cb)
    on-arc : i ≡ add (toℕ (F.fromℕ< k<t)) a
    on-arc = c-injective i (add (toℕ (F.fromℕ< k<t)) a)
      (sym (trans (cong (λ u → c (add u a)) (toℕ-fromℕ< k<t))
        (trans (c-add k (NP.≤-<-trans (NP.≤-reflexive (NP.m+[n∸m]≡n ca≤ci)) (NP.≤-<-trans ci≤cb cb<n)))
          (NP.m+[n∸m]≡n ca≤ci))))

  arc-to-member : ∀ i → arcM a t i ≡ true → lookup C i ≡ true
  arc-to-member i on = subst (λ j → lookup C j ≡ true) j≡i hj
    where
    w : Σ (Fin t) (λ k′ → (i ≐ add (toℕ k′) a) ≡ true)
    w = Comp.any-witness V (λ k′ → i ≐ add (toℕ k′) a) on
    k : ℕ
    k = toℕ (proj₁ w)
    i≡ : i ≡ add k a
    i≡ = does-sound {i} {add k a} (proj₂ w)
    bound : c a + k ≤ c b
    bound = NP.≤-trans (NP.+-monoʳ-≤ (c a) (NP.≤-pred (toℕ<n (proj₁ w)))) (NP.≤-reflexive (NP.m+[n∸m]≡n ca≤cb))
    ci : c i ≡ c a + k
    ci = trans (cong c i≡) (c-add k (NP.≤-<-trans bound cb<n))
    found : ∃ λ j → lookup C j ≡ true × c j ≡ c i
    found = ivt {a} {b} pathAB ha (c i)
      (NP.≤-trans (NP.m≤m+n (c a) k) (NP.≤-reflexive (sym ci)))
      (NP.≤-trans (NP.≤-reflexive ci) bound)
    j≡i : proj₁ found ≡ i
    j≡i = c-injective (proj₁ found) i (proj₂ (proj₂ found))
    hj : lookup C (proj₁ found) ≡ true
    hj = proj₁ (proj₂ found)

  pointwise : ∀ i → lookup C i ≡ arcM a t i
  pointwise i = bool-ext (lookup C i) (arcM a t i) (member-to-arc i) (arc-to-member i)

  same : C ≡ arc a t
  same = trans (sym (tabulate∘lookup C)) (tabulate-cong pointwise)

  t≤n : t ≤ n
  t≤n = NP.≤-trans (s≤s (NP.m∸n≤m (c b) (c a))) cb<n

  t≡s : t ≡ s
  t≡s = trans (sym (arc-size a t t≤n)) (trans (cong size (sym same)) sizeC)

-- Keep the decision-to-witness bridge separate from the geometric proof.
abstract
  path-from-conn : ∀ (C : Vec Bool n) → conn C ≡ true →
    ∀ x y → lookup C x ≡ true → lookup C y ≡ true →
    Star (Comp.Within.Adj V C) x y
  path-from-conn C connC x y hx hy = Comp.Within.reach-path V C reach-xy
    where
    P : Fin n → Bool
    P f = all (λ g′ → Data.Bool.Base.not (lookup C f ∧ lookup C g′) ∨ Comp.Within.reach V C f g′)
    row : (Data.Bool.Base.not (lookup C x ∧ lookup C y) ∨ Comp.Within.reach V C x y) ≡ true
    row = all-elim (λ g′ → Data.Bool.Base.not (lookup C x ∧ lookup C g′) ∨ Comp.Within.reach V C x g′) (all-elim P connC x) y
    pick : ∀ p q r → p ≡ true → q ≡ true → (Data.Bool.Base.not (p ∧ q) ∨ r) ≡ true → r ≡ true
    pick true true r _ _ h = h
    reach-xy : Comp.Within.reach V C x y ≡ true
    reach-xy = pick (lookup C x) (lookup C y) (Comp.Within.reach V C x y) hx hy row

connected-arc : ∀ (C : Vec Bool n) s → conn C ≡ true → size C ≡ s → 1 ≤ s → s < n → ∃ λ a → C ≡ arc a s
connected-arc C s connC sizeC 1≤s s<n =
  connected-arc-core C s g a b (proj₂ gm) ha hb
    (proj₂ (proj₂ mn)) (proj₂ (proj₂ mx)) (path-from-conn C connC a b ha hb) sizeC
  where
  gm : ∃ λ g′ → lookup C g′ ≡ false
  gm = missing C (NP.≤-<-trans (NP.≤-reflexive sizeC) s<n)
  g : Fin n
  g = proj₁ gm
  open CutStep g using (c)
  p₀ : ∃ λ i → lookup C i ≡ true
  p₀ = present C (NP.≤-trans 1≤s (NP.≤-reflexive (sym sizeC)))
  mn : ∃ λ a′ → lookup C a′ ≡ true × (∀ i → lookup C i ≡ true → c a′ ≤ c i)
  mn = argmin (lookup C) c (proj₁ p₀) (proj₂ p₀)
  mx : ∃ λ b′ → lookup C b′ ≡ true × (∀ i → lookup C i ≡ true → c i ≤ c b′)
  mx = argmax (lookup C) c (proj₁ p₀) (proj₂ p₀)
  a b : Fin n
  a = proj₁ mn
  b = proj₁ mx
  ha : lookup C a ≡ true
  ha = proj₁ (proj₂ mn)
  hb : lookup C b ≡ true
  hb = proj₁ (proj₂ mx)

------------------------------------------------------------------------
-- An arc of t < n edges covers t + 1 vertices.

private
  arc-at : ∀ a t k → k < t → arcM a t (add k a) ≡ true
  arc-at a t k k<t = any-intro (λ j → add k a ≐ add (toℕ j) a) (F.fromℕ< k<t)
    (subst (λ u → (add k a ≐ add u a) ≡ true) (sym (toℕ-fromℕ< k<t)) (≐-refl (add k a)))

  arc-witness : ∀ a t i → arcM a t i ≡ true → ∃ λ k → k < t × i ≡ add k a
  arc-witness a t i h = let w = Comp.any-witness V (λ j → i ≐ add (toℕ j) a) h in
    toℕ (proj₁ w) , toℕ<n (proj₁ w) , does-sound {i} (proj₂ w)

  next-add : ∀ k a → next (add k a) ≡ add (suc k) a
  next-add k a = trans (add-add 1 k a) (cong (λ u → add u a) (NP.+-comm k 1))

  or-intro₁ : ∀ {x} y → x ≡ true → (x ∨ y) ≡ true
  or-intro₁ y refl = refl

  or-intro₂ : ∀ x {y} → y ≡ true → (x ∨ y) ≡ true
  or-intro₂ true _ = refl
  or-intro₂ false h = h

  and-intro : ∀ {x y} → x ≡ true → y ≡ true → (x ∧ y) ≡ true
  and-intro refl refl = refl

-- v is covered by arc a t iff v is on arc a (t + 1).
cover-arc : ∀ a t → 1 ≤ t → ∀ v → cover (arc a t) v ≡ arcM a (suc t) v
cover-arc a t 1≤t v = bool-ext _ _ forth back
  where
  forth : cover (arc a t) v ≡ true → arcM a (suc t) v ≡ true
  forth h with Comp.any-witness V (λ e → lookup (arc a t) e ∧ V e v) h
  ... | e , he with ∧-true {lookup (arc a t) e} {V e v} he
  ...   | ine , ve with arc-witness a t e (trans (sym (lookup∘tabulate (arcM a t) e)) ine)
  ...     | k , k<t , refl with or-cases {v ≐ add k a} {v ≐ next (add k a)} ve
  ...       | inj₁ x = subst (λ y → arcM a (suc t) y ≡ true) (sym (does-sound {v} x)) (arc-at a (suc t) k (NP.m≤n⇒m≤1+n k<t))
  ...       | inj₂ x = subst (λ y → arcM a (suc t) y ≡ true) (sym (trans (does-sound {v} x) (next-add k a))) (arc-at a (suc t) (suc k) (s≤s k<t))
  back : arcM a (suc t) v ≡ true → cover (arc a t) v ≡ true
  back h with arc-witness a (suc t) v h
  ... | k , s≤s k≤t , refl with k NP.<? t
  ...   | yes k<t = any-intro (λ e → lookup (arc a t) e ∧ V e (add k a)) (add k a)
            (and-intro (trans (lookup∘tabulate (arcM a t) (add k a)) (arc-at a t k k<t)) (or-intro₁ _ (≐-refl (add k a))))
  ...   | no k≮t with k | NP.≤-antisym k≤t (NP.≮⇒≥ k≮t)
  ...     | .t | refl = any-intro (λ e → lookup (arc a t) e ∧ V e (add t a)) (add t′ a)
            (and-intro (trans (lookup∘tabulate (arcM a t) (add t′ a)) (arc-at a t t′ t′<t))
              (or-intro₂ _ (subst (λ y → (add t a ≐ y) ≡ true) (sym (trans (next-add t′ a) (cong (λ u → add u a) st′))) (≐-refl (add t a)))))
    where
    t′ = t ∸ 1
    st′ : suc t′ ≡ t
    st′ = NP.m+[n∸m]≡n 1≤t
    t′<t : t′ < t
    t′<t = NP.≤-reflexive st′

-- |⋃ arc a t| = t + 1 for 1 ≤ t < n.
arc-cover : ∀ a t → 1 ≤ t → t < n → usize (arc a t) ≡ suc t
arc-cover a t 1≤t t<n = trans (Σℕ-cong {n} (λ v → cong ιℕ (trans (cover-arc a t 1≤t v) (sym (lookup∘tabulate (arcM a (suc t)) v)))))
  (arc-size a (suc t) t<n)
