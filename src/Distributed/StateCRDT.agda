------------------------------------------------------------------------
-- Convergence of state-based CRDTs
--
-- A state-based CRDT keeps replica states in a join-semilattice; merging
-- is the join and local updates are inflations.  A replica that has
-- received the updates xs, in any order and possibly repeated, is in
-- state ⋁ xs.  Since ⋁ xs is the least upper bound of the elements of
-- xs (`upper`, `least`):
--
--   * converge     : replicas that received the same set of updates are
--                    in equal states (strong eventual consistency);
--   * merge-states : merging two replicas gives ⋁ of all their updates;
--   * grow         : receiving more updates only increases the state.
--
-- Convergence needs only that the delivered sets agree; delivery order,
-- duplication and the network are irrelevant.  Liveness (every update is
-- eventually delivered) is an assumption about the network and is not
-- modelled here.
--
-- Reference: M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski,
-- "Conflict-free replicated data types", SSS 2011, LNCS 6976,
-- doi:10.1007/978-3-642-24550-3_29, Proposition 2.1 (state-based
-- objects whose states form a monotonic semilattice converge).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Lattice.Bundles using (BoundedJoinSemilattice)

module Distributed.StateCRDT {c ℓ₁ ℓ₂} (L : BoundedJoinSemilattice c ℓ₁ ℓ₂) where

open BoundedJoinSemilattice L

open import Data.List.Base using (List; []; _∷_; _++_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as ≡ using ()

-- The state after receiving xs: the join of all updates.
⋁ : List Carrier → Carrier
⋁ = foldr _∨_ ⊥

upper : ∀ {e xs} → e ∈ xs → e ≤ ⋁ xs
upper {xs = x ∷ xs} (here ≡.refl) = x≤x∨y x (⋁ xs)
upper {xs = x ∷ xs} (there e∈) = trans (upper e∈) (y≤x∨y x (⋁ xs))

least : ∀ {z} xs → (∀ {e} → e ∈ xs → e ≤ z) → ⋁ xs ≤ z
least []       _     = minimum _
least (x ∷ xs) bound = ∨-least (bound (here ≡.refl)) (least xs (λ e∈ → bound (there e∈)))

-- One replica's state is below another's if its updates are a subset.
grow : ∀ {xs ys} → (∀ {e} → e ∈ xs → e ∈ ys) → ⋁ xs ≤ ⋁ ys
grow {xs} sub = least xs (λ e∈ → upper (sub e∈))

converge : ∀ {xs ys} → (∀ {e} → e ∈ xs → e ∈ ys) → (∀ {e} → e ∈ ys → e ∈ xs) →
           ⋁ xs ≈ ⋁ ys
converge xs⊆ys ys⊆xs = antisym (grow xs⊆ys) (grow ys⊆xs)

merge-states : ∀ xs ys → ⋁ xs ∨ ⋁ ys ≈ ⋁ (xs ++ ys)
merge-states xs ys = antisym
  (∨-least (grow {xs} {xs ++ ys} ∈-++⁺ˡ) (grow {ys} {xs ++ ys} (∈-++⁺ʳ xs)))
  (least (xs ++ ys) λ e∈ → case (∈-++⁻ xs e∈))
  where
  case : ∀ {e} → _ → e ≤ ⋁ xs ∨ ⋁ ys
  case (inj₁ e∈xs) = trans (upper e∈xs) (x≤x∨y _ _)
  case (inj₂ e∈ys) = trans (upper e∈ys) (y≤x∨y _ _)
