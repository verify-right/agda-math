{-# OPTIONS --safe --without-K #-}
-- [[1, 2], [3, 4]] · [[5, 6], [7, 8]] = [[19, 22], [43, 50]], computed
-- with seven multiplications.
module Matrix.StrassenExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Strassen +-*-commutativeRing

product : strassenMul [ + 1 , + 2 , + 3 , + 4 ] [ + 5 , + 6 , + 7 , + 8 ] ≡ [ + 19 , + 22 , + 43 , + 50 ]
product = refl
