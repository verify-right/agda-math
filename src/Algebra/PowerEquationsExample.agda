{-# OPTIONS --safe --without-K #-}
-- ℤ/12, a = 4, b = 6: g = 2 with 2·4 = 2 + 1·6, a′ = 2, b′ = 3.
-- (1) 4x = 4, 6x = 6: e = 2·4 − 6 = 2, conditions 4 = 2·2, 6 = 3·2 hold;
--     x = 7 solves 2x = 2, hence the system.
-- (2) 4x = 4, 6x = 3: e = 8 − 3 = 5 and 2·5 = 10 ≠ 4, so no solution.
module Algebra.PowerEquationsExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin using (#_)
open import Data.Product.Base using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Empty
open import Algebra.Bundles using (AbelianGroup)
open import Fourier.Enumeration using (Group)
open import Fourier.CyclicGroup 11 using (cyclic)

Z12 : AbelianGroup _ _
Z12 = record { isAbelianGroup = Group.laws cyclic }

open import Algebra.PowerEquations Z12 4 6 2 2 1 2 3 refl refl refl

three four six seven : Fin 12
three = # 3
four = # 4
six = # 6
seven = # 7

solution : Solves four six seven
solution = proj₂ (solves⇔ {four} {six} {seven}) (refl , refl , refl)

no-solution : ∀ x → Solves four three x → Data.Empty.⊥
no-solution = obstruction {four} {three} (λ { (() , _) })

