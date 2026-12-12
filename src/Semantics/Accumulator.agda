------------------------------------------------------------------------
-- Accumulator introduction for monoid folds
--
-- The specification  fold xs = x₁ ∙ (x₂ ∙ (⋯ ∙ ε))  (a right fold) uses
-- stack depth proportional to the list.  The tail-recursive version
-- foldl _∙_ a xs carries an accumulator.  In any monoid
--
--   foldl _∙_ a xs ≈ a ∙ fold xs                       (`accumulate`),
--
-- so foldl _∙_ ε computes the specification (`tail-recursive`).  Folds
-- of concatenations split (`fold-++`), which justifies chunked or
-- parallel evaluation.  Only associativity and the unit laws are used.
--
-- Reference: R. Bird, "Introduction to Functional Programming using
-- Haskell", 2nd ed., §4.5 (the duality theorems for foldl and foldr);
-- R. Bird and O. de Moor, "Algebra of Programming", 1997.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (Monoid)

module Semantics.Accumulator {c ℓ} (M : Monoid c ℓ) where

open Monoid M
open import Data.List.Base using (List; []; _∷_; _++_; foldl; foldr)
open import Relation.Binary.Reasoning.Setoid setoid

fold : List Carrier → Carrier
fold = foldr _∙_ ε

accumulate : ∀ a xs → foldl _∙_ a xs ≈ a ∙ fold xs
accumulate a []       = sym (identityʳ a)
accumulate a (x ∷ xs) = begin
  foldl _∙_ (a ∙ x) xs   ≈⟨ accumulate (a ∙ x) xs ⟩
  (a ∙ x) ∙ fold xs      ≈⟨ assoc a x (fold xs) ⟩
  a ∙ (x ∙ fold xs)      ∎

tail-recursive : ∀ xs → foldl _∙_ ε xs ≈ fold xs
tail-recursive xs = trans (accumulate ε xs) (identityˡ (fold xs))

fold-++ : ∀ xs ys → fold (xs ++ ys) ≈ fold xs ∙ fold ys
fold-++ []       ys = sym (identityˡ (fold ys))
fold-++ (x ∷ xs) ys = begin
  x ∙ fold (xs ++ ys)      ≈⟨ ∙-congˡ (fold-++ xs ys) ⟩
  x ∙ (fold xs ∙ fold ys)  ≈⟨ sym (assoc x (fold xs) (fold ys)) ⟩
  (x ∙ fold xs) ∙ fold ys  ∎
