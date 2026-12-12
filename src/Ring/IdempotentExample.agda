{-# OPTIONS --safe --without-K #-}

-- In ℤ/6: 3 and 4 are idempotent (9 ≡ 3, 16 ≡ 4) and orthogonal
-- (12 ≡ 0), so 3 + 4 ≡ 1 is idempotent: ℤ/6 ≅ ℤ/2 × ℤ/3.
module Ring.IdempotentExample where

open import Relation.Binary.PropositionalEquality using (refl)
open import Modular.Ring 4 using (commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing commutativeRing using (_+_)
open import Ring.Idempotent commutativeRing

three-plus-four : Idempotent (3 + 4)
three-plus-four = orthogonal-sum {e = 3} {f = 4} refl refl refl
