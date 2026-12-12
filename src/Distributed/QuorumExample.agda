{-# OPTIONS --safe --without-K #-}

-- Four replicas (f = 1): quorums {0,1,2} and {1,2,3} share node 1, which
-- `intersect` finds.
module Distributed.QuorumExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; inside; outside)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (proj₁)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Distributed.Quorum

p q : Subset 4
p = inside ∷ inside ∷ inside ∷ outside ∷ []
q = outside ∷ inside ∷ inside ∷ inside ∷ []

common : proj₁ (intersect p q (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))) ≡ Data.Fin.Base.suc Data.Fin.Base.zero
common = refl
