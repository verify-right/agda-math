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
-- (`connected-arc`, in progress). An arc of s < n edges covers s + 1 vertices
-- (`arc-cover`). Hence the cluster weights of the cycle satisfy
--   D_s ≤ n·q(s + 1)  (1 ≤ s < n),     D_n ≤ q(n)        (`cycle-clusters`),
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
open import Data.Empty using (⊥-elim)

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
