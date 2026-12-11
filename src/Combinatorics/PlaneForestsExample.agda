{-# OPTIONS --safe --without-K #-}
-- Catalan numbers 1, 1, 2, 5, 14 (`catalans`); T(2, 3) = 4 = (2/3)·C(6, 1)
-- and T(3, 5) = 27 = (3/5)·C(10, 2), matching the closed form (`T-values`);
-- the enumeration agrees (`listed`).
module Combinatorics.PlaneForestsExample where

open import Data.List.Base using (length)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.PlaneForests

catalans : (C 0 ≡ 1) × (C 1 ≡ 1) × (C 2 ≡ 2) × (C 3 ≡ 5) × (C 4 ≡ 14)
catalans = refl , refl , refl , refl , refl

T-values : (T 2 3 ≡ 4) × (T 3 5 ≡ 27)
T-values = refl , refl

listed : length (forests 2 3) ≡ 4
listed = refl
