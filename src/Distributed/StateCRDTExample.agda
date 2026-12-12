{-# OPTIONS --safe --without-K #-}

-- A max-register: states ℕ, merge = max.  Two replicas receiving the
-- writes 3, 7, 5 in different orders, one with a duplicate, agree.
module Distributed.StateCRDTExample where

open import Data.List.Base using (_∷_; [])
open import Data.Nat.Base using (ℕ; _⊔_; _≤_; z≤n)
open import Data.Nat.Properties using (≤-isPartialOrder; m≤m⊔n; m≤n⊔m; ⊔-lub)
open import Relation.Binary.Lattice.Bundles using (BoundedJoinSemilattice)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

MaxRegister : BoundedJoinSemilattice _ _ _
MaxRegister = record
  { _∨_ = _⊔_ ; ⊥ = 0
  ; isBoundedJoinSemilattice = record
    { isJoinSemilattice = record
      { isPartialOrder = ≤-isPartialOrder
      ; supremum = λ x y → m≤m⊔n x y , m≤n⊔m x y , λ z → ⊔-lub }
    ; minimum = λ _ → z≤n } }
  where open import Data.Product.Base using (_,_)

open import Distributed.StateCRDT MaxRegister

replica₁ : ⋁ (3 ∷ 7 ∷ 5 ∷ []) ≡ 7
replica₁ = refl

replica₂ : ⋁ (5 ∷ 3 ∷ 5 ∷ 7 ∷ []) ≡ 7
replica₂ = refl
