{-# OPTIONS --safe --without-K #-}
-- Linear search for the first list element passing a Boolean test.
--   `first-sound`: a returned element passes the test and is in the list;
--   `first-complete`: if some element passes, an element is returned.
module Search.First where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

first : ∀ {a} {A : Set a} → (A → Bool) → List A → Maybe A
first p [] = nothing
first p (a ∷ as) = if p a then just a else first p as

first-sound : ∀ {a} {A : Set a} (p : A → Bool) as {x} → first p as ≡ just x → p x ≡ true × x ∈ as
first-sound p (a ∷ as) e with p a in pa
first-sound p (a ∷ as) refl | true = pa , here refl
... | false with first-sound p as e
... | px , m = px , there m

first-complete : ∀ {a} {A : Set a} (p : A → Bool) as {y} → y ∈ as → p y ≡ true → ∃[ x ] first p as ≡ just x
first-complete p (a ∷ as) (here refl) py with p a
... | true = a , refl
first-complete p (a ∷ as) (here refl) () | false
first-complete p (a ∷ as) (there m) py with p a
... | true = a , refl
... | false = first-complete p as m py
