{-# OPTIONS --safe --without-K #-}

-- Two threads on a state (x, y): thread one increments x, thread two
-- increments y.  Thread one maintains 1 ≤ x and guarantees that y does
-- not decrease; thread two symmetrically.  Every schedule preserves
-- 1 ≤ x ∧ 1 ≤ y.
module Semantics.RelyGuaranteeExample where

open import Data.List.Base using (_∷_; [])
open import Data.Nat.Base using (ℕ; suc; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Semantics.RelyGuarantee

State = ℕ × ℕ

Step : Thread → State → State → Set
Step one (x , y) (x′ , y′) = x′ ≡ suc x × y′ ≡ y
Step two (x , y) (x′ , y′) = x′ ≡ x × y′ ≡ suc y

P : Thread → State → Set
P one s = 1 ≤ proj₁ s
P two s = 1 ≤ proj₂ s

-- Thread i guarantees the other thread's component does not decrease;
-- it relies on its own component not decreasing.
G R : Thread → State → State → Set
G one s s′ = proj₂ s ≤ proj₂ s′
G two s s′ = proj₁ s ≤ proj₁ s′
R one s s′ = proj₁ s ≤ proj₁ s′
R two s s′ = proj₂ s ≤ proj₂ s′

own : ∀ i {x y} → P i x → Step i x y → P i y × G i x y
own one p (refl , refl) = ≤-trans p (n≤1+n _) , ≤-refl
own two p (refl , refl) = ≤-trans p (n≤1+n _) , ≤-refl

stable : ∀ i {x y} → P i x → R i x y → P i y
stable one p r = ≤-trans p r
stable two p r = ≤-trans p r

open RG Step P G R own stable (λ g → g) (λ g → g)

schedule : Run Step (one ∷ two ∷ two ∷ one ∷ []) (1 , 1) (3 , 3)
schedule = step (refl , refl) (step (refl , refl) (step (refl , refl) (step (refl , refl) done)))

both-positive : Both (3 , 3)
both-positive = interleaving (s≤s z≤n , s≤s z≤n) schedule
