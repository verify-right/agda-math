{-# OPTIONS --safe --without-K #-}
-- For the reduced basis R₂ of `Lattice.LLLExamples`, ‖b₀‖² ≤ 2·‖v‖² for
-- the lattice vector v = b₀ − b₁.
module Lattice.LLLApproximationExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (1ℤ; -1ℤ)
open import Data.Product.Base using (_,_)
open import Lattice.LLL using (basis)
open import Lattice.LLLExamples using (R₂)
open import Lattice.LLLBoundsExample using (lll-proof)
open import Lattice.LLLApproximation using (approximation)

bound = approximation (basis R₂) lll-proof (λ { zero → 1ℤ ; (suc zero) → -1ℤ }) (zero , λ ())
