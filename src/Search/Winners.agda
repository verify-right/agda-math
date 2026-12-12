{-# OPTIONS --safe --without-K #-}
-- All maximizers of a total preorder on a finite list.
--
-- For a decidable, transitive and total relation x ≼ y ("y scores at least
-- as well as x"), `best` returns an element m of a nonempty list with
-- z ≼ m for every z in the list. The winners are the elements y of the list
-- with m ≼ y (`winners`, a filter). They are exactly the maximizers, ties
-- included (`winners-sound`, `winners-complete`):
--   y ∈ winners xs  ⇔  y ∈ xs and z ≼ y for every z ∈ xs,
-- and a nonempty list has a winner (`best-wins`). Maximizers transport
-- along any map f that preserves and reflects the order,
-- x ≼ y ⇔ f x ≼′ f y (`transport-to`, `transport-from`): y′ maximizes over map f xs iff
-- y′ = f y for a maximizer y over xs. This is the step that projects a
-- search over triples (a, b, a + b) to a search over pairs without losing
-- ties.
-- Constructive counterpart of the tie-preserving projection in OpenAI math
--   (pinned 2c4c41b), lean/OAI/NumberTheory/ABC/Effective/OptimalSearch.lean,
--   `optimal_search_of_log_radical_bound` (the generic search step only; the
--   abc-specific cutoff and ratio bound are not formalized here).
module Search.Winners where

open import Level using (Level)
open import Data.List.Base using (List; []; _∷_; filter; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Transitive; Total; Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

-- y is a maximizer of xs.
Maximal : ∀ {a ℓ} {A : Set a} → Rel A ℓ → List A → A → Set _
Maximal _≼_ xs y = y ∈ xs × (∀ {z} → z ∈ xs → z ≼ y)

module _ {a ℓ} {A : Set a} (_≼_ : Rel A ℓ) (_≼?_ : Decidable _≼_)
         (≼-trans : Transitive _≼_) (≼-total : Total _≼_) where

  reflexive : ∀ x → x ≼ x
  reflexive x with ≼-total x x
  ... | inj₁ p = p
  ... | inj₂ p = p

  best : ∀ x xs → Σ A (Maximal _≼_ (x ∷ xs))
  best x [] = x , here refl , λ { (here refl) → reflexive x }
  best x (y ∷ ys) with best y ys
  ... | m , m∈ , top with x ≼? m
  ...   | yes x≼m = m , there m∈ , λ { (here refl) → x≼m ; (there z∈) → top z∈ }
  ...   | no x⋠m = x , here refl , λ { (here refl) → reflexive x ; (there z∈) → ≼-trans (top z∈) m≼x }
    where
    m≼x : m ≼ x
    m≼x with ≼-total x m
    ... | inj₁ p = Data.Empty.⊥-elim (x⋠m p) where import Data.Empty
    ... | inj₂ p = p

  winners : List A → List A
  winners [] = []
  winners (x ∷ xs) = filter (λ y → proj₁ (best x xs) ≼? y) (x ∷ xs)

  winners-sound : ∀ xs {y} → y ∈ winners xs → Maximal _≼_ xs y
  winners-sound [] ()
  winners-sound (x ∷ xs) y∈ with ∈-filter⁻ (λ y → proj₁ (best x xs) ≼? y) {xs = x ∷ xs} y∈
  ... | y∈xs , m≼y = y∈xs , λ z∈ → ≼-trans (proj₂ (proj₂ (best x xs)) z∈) m≼y

  winners-complete : ∀ xs {y} → Maximal _≼_ xs y → y ∈ winners xs
  winners-complete (x ∷ xs) (y∈ , top) =
    ∈-filter⁺ (λ y → proj₁ (best x xs) ≼? y) y∈ (top (proj₁ (proj₂ (best x xs))))

  best-wins : ∀ x xs → proj₁ (best x xs) ∈ winners (x ∷ xs)
  best-wins x xs = winners-complete (x ∷ xs) (proj₂ (best x xs))

-- Transport of maximizers along an order embedding.
module _ {a b ℓ ℓ′} {A : Set a} {B : Set b} (_≼_ : Rel A ℓ) (_≼′_ : Rel B ℓ′)
         (f : A → B) (preserve : ∀ {x y} → x ≼ y → f x ≼′ f y) (reflect : ∀ {x y} → f x ≼′ f y → x ≼ y) where

  transport-to : ∀ xs {y′} → Maximal _≼′_ (map f xs) y′ → Σ A λ y → Maximal _≼_ xs y × f y ≡ y′
  transport-to xs (y′∈ , top) with ∈-map⁻ f y′∈
  ... | y , y∈ , refl = y , (y∈ , λ z∈ → reflect (top (∈-map⁺ f z∈))) , refl

  transport-from : ∀ xs {y} → Maximal _≼_ xs y → Maximal _≼′_ (map f xs) (f y)
  transport-from xs {y} (y∈ , top) = ∈-map⁺ f y∈ , lift
    where
    lift : ∀ {z′} → z′ ∈ map f xs → z′ ≼′ f y
    lift z′∈ with ∈-map⁻ f z′∈
    ... | z , z∈ , refl = preserve (top z∈)
