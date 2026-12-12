------------------------------------------------------------------------
-- Lawful monads and their Kleisli categories
--
-- A monad on Set is given by return and bind with the three monad laws,
-- stated with propositional equality and pointwise equality of
-- continuations (no function extensionality).  Kleisli composition
-- f >=> g = λ x → f x >>= g of effectful functions A → M B is then
-- associative with unit `return` (`>=>-assoc`, `>=>-identityˡ/ʳ`):
-- effectful programs compose like ordinary functions.  Instances: the
-- cost monad (Semantics.Cost) and Maybe (partial functions).
--
-- Reference: E. Moggi, "Notions of computation and monads", Information
-- and Computation 93(1), 1991, doi:10.1016/0890-5401(91)90052-4
-- (Kleisli triples); S. Mac Lane, "Categories for the Working
-- Mathematician", 2nd ed., §VI.5.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Category.Kleisli where

open import Level using (Level; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

record Monad ℓ : Set (suc ℓ) where
  infixl 1 _>>=_
  field
    M      : Set ℓ → Set ℓ
    return : ∀ {A} → A → M A
    _>>=_  : ∀ {A B} → M A → (A → M B) → M B
    >>=-cong : ∀ {A B} (m : M A) {f g : A → M B} → (∀ x → f x ≡ g x) → (m >>= f) ≡ (m >>= g)
    left-identity  : ∀ {A B} (x : A) (f : A → M B) → (return x >>= f) ≡ f x
    right-identity : ∀ {A} (m : M A) → (m >>= return) ≡ m
    assoc : ∀ {A B C} (m : M A) (f : A → M B) (g : B → M C) →
            ((m >>= f) >>= g) ≡ (m >>= λ x → f x >>= g)

  infixr 1 _>=>_
  _>=>_ : ∀ {A B C : Set ℓ} → (A → M B) → (B → M C) → A → M C
  (f >=> g) x = f x >>= g

  >=>-identityˡ : ∀ {A B} (f : A → M B) x → (return >=> f) x ≡ f x
  >=>-identityˡ f x = left-identity x f

  >=>-identityʳ : ∀ {A B} (f : A → M B) x → (f >=> return) x ≡ f x
  >=>-identityʳ f x = right-identity (f x)

  >=>-assoc : ∀ {A B C D} (f : A → M B) (g : B → M C) (h : C → M D) x →
              ((f >=> g) >=> h) x ≡ (f >=> (g >=> h)) x
  >=>-assoc f g h x = assoc (f x) g h

------------------------------------------------------------------------
-- Instances

open import Data.Maybe.Base using (Maybe; just; nothing)

maybe : ∀ {ℓ} → Monad ℓ
maybe = record
  { M = Maybe ; return = just
  ; _>>=_ = λ { nothing f → nothing ; (just x) f → f x }
  ; >>=-cong = λ { nothing eq → refl ; (just x) eq → eq x }
  ; left-identity = λ x f → refl
  ; right-identity = λ { nothing → refl ; (just x) → refl }
  ; assoc = λ { nothing f g → refl ; (just x) f g → refl } }

import Semantics.Cost as C
open import Data.Product.Base using (_,_)

cost : ∀ {ℓ} → Monad ℓ
cost = record
  { M = C.Cost ; return = C.return ; _>>=_ = C._>>=_
  ; >>=-cong = λ { (k , x) eq → cong₂′ k (eq x) }
  ; left-identity = C.left-identity
  ; right-identity = C.right-identity
  ; assoc = C.assoc }
  where
  open import Data.Nat.Base using (_+_)
  cong₂′ : ∀ {B : Set _} k {u v : C.Cost B} → u ≡ v →
           (k + C.cost u , C.value u) ≡ (k + C.cost v , C.value v)
  cong₂′ k refl = refl
