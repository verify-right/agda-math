{-# OPTIONS --safe --without-K #-}
-- The intertwining bound over ℤ, as a bimodule over itself, with the
-- absolute value as norm into ℕ. Contractions of ℤ are -1, 0 and 1.
module Intertwining.Examples where

open import Data.Nat.Base as ℕ using (ℕ; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (ℤ; +_; -[1+_]; ∣_∣; _*_)
import Data.Integer.Properties as ℤP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
import Algebra.Module.Construct.TensorUnit as TensorUnit
open import Polynomial.Perturbation (TensorUnit.bimodule {R = ℤP.+-*-ring}) using (δ)
import Intertwining.Bound

module B = Intertwining.Bound (TensorUnit.bimodule {R = ℤP.+-*-ring}) ℕP.+-*-commutativeSemiring
  ℕ._≤_ ℕP.≤-isPreorder ℕP.+-mono-≤ ℕP.*-mono-≤

absolute : B.Norms
absolute = record
  { ‖_‖ᴿ = ∣_∣ ; ‖_‖ˢ = ∣_∣ ; ‖_‖ᴹ = ∣_∣
  ; ᴹ-cong = cong ∣_∣
  ; ˢ-zero = z≤n ; ᴹ-zero = z≤n
  ; ˢ-+ = ℤP.∣i+j∣≤∣i∣+∣j∣ ; ᴹ-+ = ℤP.∣i+j∣≤∣i∣+∣j∣
  ; ˢ-* = λ x y → ℕP.≤-reflexive (ℤP.abs-* x y)
  ; ᴹ-*ₗ = λ x y → ℕP.≤-reflexive (ℤP.abs-* x y)
  ; ᴹ-*ᵣ = λ x y → ℕP.≤-reflexive (ℤP.abs-* x y) }

open import Polynomial.Vector (ℤP.+-*-semiring) using (eval)

-- p = 1 + 2X + 5X³, a = -1, b = 1, w = 3.
p : Vec ℤ 4
p = + 1 ∷ + 2 ∷ + 0 ∷ + 5 ∷ []

-- Σₖ k|pₖ| = 1·2 + 3·5 = 17.
weight : B.weight absolute p ≡ 17
weight = refl

-- p(-1)·3 - 3·p(1) = -18 - 24 = -42, and -1·3 - 3·1 = -6.
defect : δ (+ 3) (eval p -[1+ 0 ]) (eval p (+ 1)) ≡ -[1+ 41 ]
defect = refl

-- So 42 ≤ 17 · 6.
bound : ∣ δ (+ 3) (eval p -[1+ 0 ]) (eval p (+ 1)) ∣ ℕ.≤ 17 ℕ.* ∣ δ (+ 3) -[1+ 0 ] (+ 1) ∣
bound = B.defect-bound absolute p p (+ 3) -[1+ 0 ] (+ 1) ℕP.≤-refl ℕP.≤-refl
  (λ i → ℤP.*-comm _ (+ 3))
