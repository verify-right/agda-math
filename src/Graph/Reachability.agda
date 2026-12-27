{-# OPTIONS --safe --without-K #-}
-- Reachability in a decidable relation on Fin n.
--
-- A walk of length ℓ from i to j follows ℓ edges of R (`Walk`). Every
-- walk can be shortened to a simple walk, whose vertices are pairwise
-- distinct (`shortcut`), by dropping steps (`shortcut-subwalk`): shorten the tail, then cut it at the first
-- vertex if that vertex reappears. A simple walk visits ℓ + 1 distinct
-- vertices of Fin n, so ℓ < n (`simple-length`). Hence j is reachable
-- from i (reflexive-transitive closure, stdlib `Star`) exactly when a walk
-- of length < n exists, and `reachable?` decides reachability, returning
-- a walk as witness (`walk⇒star`, `star⇒walk`). Empty walks make every
-- vertex reachable from itself; cycles and disconnected vertices need no
-- special treatment.
-- `preserve`: an invariant preserved by every edge holds along every path.
-- Reference: R. Diestel, Graph Theory, 5th ed., GTM 173, Springer, 2017,
--   §1.3 (every walk from i to j contains a path from i to j).
-- Related: stdlib `Relation.Binary.Construct.Closure.ReflexiveTransitive`.
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (Dec; yes; no; ¬_)
module Graph.Reachability {n : ℕ} (R : Fin n → Fin n → Set)
  (R? : ∀ i j → Dec (R i j)) where

import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_; any?; injective⇒≤)
open import Data.List.Base using (List; []; _∷_; length; lookup)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.DecPropositional (_≟_ {n}) using (_∈?_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong; subst)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅_) renaming (ε to done)

data Walk : Fin n → Fin n → ℕ → Set where
  stop : ∀ {i} → Walk i i 0
  step : ∀ {i m j ℓ} → R i m → Walk m j ℓ → Walk i j (suc ℓ)

vertices : ∀ {i j ℓ} → Walk i j ℓ → List (Fin n)
vertices {i} stop = i ∷ []
vertices {i} (step _ w) = i ∷ vertices w

vertices-length : ∀ {i j ℓ} (w : Walk i j ℓ) → length (vertices w) ≡ suc ℓ
vertices-length stop = refl
vertices-length (step _ w) = cong suc (vertices-length w)

Simple : ∀ {i j ℓ} → Walk i j ℓ → Set
Simple w = AllPairs _≢_ (vertices w)

SimpleWalk : Fin n → Fin n → Set
SimpleWalk i j = Σ ℕ λ ℓ → Σ (Walk i j ℓ) Simple

------------------------------------------------------------------------
-- Shortening walks.

-- The part of a simple walk from a visited vertex on.
cut : ∀ {i k j ℓ} (w : Walk k j ℓ) → Simple w → i ∈ vertices w → SimpleWalk i j
cut stop s (here refl) = _ , stop , s
cut (step r w) s (here refl) = _ , step r w , s
cut (step r w) (_ ∷ s) (there p) = cut w s p

shortcut : ∀ {i j ℓ} → Walk i j ℓ → SimpleWalk i j
shortcut stop = 0 , stop , [] ∷ []
shortcut {i} (step r w) with shortcut w
... | ℓ′ , w′ , s′ with i ∈? vertices w′
...   | yes p = cut w′ s′ p
...   | no ¬p = suc ℓ′ , step r w′ , ¬Any⇒All¬ (vertices w′) ¬p ∷ s′

------------------------------------------------------------------------
-- Subwalks: Subwalk w w′ when w′ arises from w by dropping steps. Walks and
-- subwalks form a category (`whole`, `then`).

data Subwalk {j} : ∀ {i i′ ℓ ℓ′} → Walk i j ℓ → Walk i′ j ℓ′ → Set where
  stop : Subwalk stop stop
  keep : ∀ {i m ℓ ℓ′} (r : R i m) {w : Walk m j ℓ} {w′ : Walk m j ℓ′} → Subwalk w w′ → Subwalk (step r w) (step r w′)
  drop : ∀ {i i′ m ℓ ℓ′} (r : R i m) {w : Walk m j ℓ} {w′ : Walk i′ j ℓ′} → Subwalk w w′ → Subwalk (step r w) w′

whole : ∀ {i j ℓ} (w : Walk i j ℓ) → Subwalk w w
whole stop = stop
whole (step r w) = keep r (whole w)

then : ∀ {a b c j ℓ ℓ′ ℓ″} {u : Walk a j ℓ} {v : Walk b j ℓ′} {w : Walk c j ℓ″} → Subwalk u v → Subwalk v w → Subwalk u w
then stop q = q
then (drop r p) q = drop r (then p q)
then (keep r p) (keep .r q) = keep r (then p q)
then (keep r p) (drop .r q) = drop r (then p q)

cut-subwalk : ∀ {i k j ℓ} (w : Walk k j ℓ) (s : Simple w) (p : i ∈ vertices w) → Subwalk w (proj₁ (proj₂ (cut w s p)))
cut-subwalk stop s (here refl) = stop
cut-subwalk (step r w) s (here refl) = whole (step r w)
cut-subwalk (step r w) (_ ∷ s) (there p) = drop r (cut-subwalk w s p)

-- Shortening only drops steps.
shortcut-subwalk : ∀ {i j ℓ} (w : Walk i j ℓ) → Subwalk w (proj₁ (proj₂ (shortcut w)))
shortcut-subwalk stop = stop
shortcut-subwalk {i} (step r w) with shortcut w | shortcut-subwalk w
... | ℓ′ , w′ , s′ | q with i ∈? vertices w′
...   | yes p = drop r (then q (cut-subwalk w′ s′ p))
...   | no ¬p = keep r q

------------------------------------------------------------------------
-- Distinct vertices: at most n of them.

private
  all-lookup : ∀ {P : Fin n → Set} {xs : List (Fin n)} → All P xs → ∀ a → P (lookup xs a)
  all-lookup (p ∷ _) zero = p
  all-lookup (_ ∷ ps) (suc a) = all-lookup ps a

  lookup-injective : ∀ {xs : List (Fin n)} → AllPairs _≢_ xs → ∀ a b → lookup xs a ≡ lookup xs b → a ≡ b
  lookup-injective (_ ∷ _) zero zero _ = refl
  lookup-injective (px ∷ _) zero (suc b) eq = ⊥-elim (all-lookup px b eq)
  lookup-injective (px ∷ _) (suc a) zero eq = ⊥-elim (all-lookup px a (sym eq))
  lookup-injective (_ ∷ ps) (suc a) (suc b) eq = cong suc (lookup-injective ps a b eq)

distinct-length : ∀ {xs : List (Fin n)} → AllPairs _≢_ xs → length xs ≤ n
distinct-length {xs} d = injective⇒≤ {f = lookup xs} λ {a} {b} → lookup-injective d a b

simple-length : ∀ {i j ℓ} (w : Walk i j ℓ) → Simple w → ℓ < n
simple-length w s = subst (_≤ n) (vertices-length w) (distinct-length s)

------------------------------------------------------------------------
-- Walks and the reflexive-transitive closure.

walk⇒star : ∀ {i j ℓ} → Walk i j ℓ → Star R i j
walk⇒star stop = done
walk⇒star (step r w) = r ◅ walk⇒star w

star⇒walk : ∀ {i j} → Star R i j → ∃ λ ℓ → Walk i j ℓ
star⇒walk done = 0 , stop
star⇒walk (r ◅ rs) = let ℓ , w = star⇒walk rs in suc ℓ , step r w

-- Reachable endpoints are joined by a simple walk of length < n.
short-walk : ∀ {i j} → Star R i j → Σ ℕ λ ℓ → ℓ < n × Walk i j ℓ
short-walk rs = let ℓ , w , s = shortcut (proj₂ (star⇒walk rs)) in ℓ , simple-length w s , w

------------------------------------------------------------------------
-- Bounded reachability and its decision.

Within : ℕ → Fin n → Fin n → Set
Within k i j = Σ ℕ λ ℓ → ℓ ≤ k × Walk i j ℓ

within? : ∀ k i j → Dec (Within k i j)
within? zero i j with i ≟ j
... | yes refl = yes (0 , z≤n , stop)
... | no ne = no λ { (.0 , z≤n , stop) → ne refl }
within? (suc k) i j with i ≟ j
... | yes refl = yes (0 , z≤n , stop)
... | no ne with any? (λ m → R? i m ×? within? k m j)
...   | yes (m , r , ℓ , le , w) = yes (suc ℓ , s≤s le , step r w)
...   | no none = no λ
          { (.0 , _ , stop) → ne refl
          ; (.(suc _) , s≤s le , step {m = m} r w) → none (m , r , _ , le , w) }

-- Reachability is decidable, with a walk of length < n as witness.
reachable? : ∀ i j → Dec (Star R i j)
reachable? i j with within? n i j
... | yes (_ , _ , w) = yes (walk⇒star w)
... | no ¬w = no λ rs → let ℓ , lt , w = short-walk rs in ¬w (ℓ , ℕP.<⇒≤ lt , w)

------------------------------------------------------------------------
-- Invariants along paths.

preserve : ∀ (I : Fin n → Set) → (∀ {i j} → R i j → I i → I j) → ∀ {i j} → Star R i j → I i → I j
preserve I step-ok done x = x
preserve I step-ok (r ◅ rs) x = preserve I step-ok rs (step-ok r x)
