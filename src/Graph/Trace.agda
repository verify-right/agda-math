{-# OPTIONS --safe --without-K #-}
-- Checking finite traces of a decidable transition relation.
--
-- A trace x₀, x₁, …, x_k is valid when R xᵢ xᵢ₊₁ for every i (`Valid`).
-- `valid?` decides validity, returning the edge witnesses (sound and
-- complete by construction). Valid traces glue at a shared state
-- (`glue`) and split into valid parts (`split`), and a valid trace from x
-- ends at a state reachable from x (`reach`).
-- Elementary; used to check replayed execution traces against a policy.
module Graph.Trace {S : Set} (R : S → S → Set) where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅_) renaming (ε to done)
open import Data.Unit.Base using (⊤; tt)

-- Valid traces starting at x.
Valid : S → List S → Set
Valid x [] = ⊤
Valid x (y ∷ ys) = R x y × Valid y ys

valid? : (∀ x y → Dec (R x y)) → ∀ x ys → Dec (Valid x ys)
valid? R? x [] = yes tt
valid? R? x (y ∷ ys) = R? x y ×? valid? R? y ys

-- The last state of a trace.
last : S → List S → S
last x [] = x
last x (y ∷ ys) = last y ys

glue : ∀ x xs ys → Valid x xs → Valid (last x xs) ys → Valid x (xs ++ ys)
glue x [] ys _ v = v
glue x (y ∷ xs) ys (r , v) w = r , glue y xs ys v w

split : ∀ x xs ys → Valid x (xs ++ ys) → Valid x xs × Valid (last x xs) ys
split x [] ys v = tt , v
split x (y ∷ xs) ys (r , v) = let a , b = split y xs ys v in (r , a) , b

reach : ∀ x ys → Valid x ys → Star R x (last x ys)
reach x [] _ = done
reach x (y ∷ ys) (r , v) = r ◅ reach y ys v
