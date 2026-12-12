{-# OPTIONS --safe --without-K #-}

module Lattice.LLLBoundsExample where

open import Data.Bool.Base using (true)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Rational.Base using (_/_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Lattice.LLL using
  (Status; reduced; out-of-fuel; IsLLL; basis; status; norm²)
open import Lattice.LLLExamples using (R₂; R₂-reduced; done?)
open import Lattice.LLLBounds using (first-vector-bound)

extract : ∀ {k n} {B : Fin k → Fin n → ℤ}
  (s : Status B) → done? s ≡ true → IsLLL B
extract (reduced p) _ = p
extract out-of-fuel ()

lll-proof : IsLLL (basis R₂)
lll-proof = extract {B = basis R₂} (status R₂) R₂-reduced

bound = first-vector-bound (basis R₂) lll-proof (suc zero)
