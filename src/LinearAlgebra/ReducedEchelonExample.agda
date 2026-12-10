{-# OPTIONS --safe --without-K #-}
-- Reduced echelon matrices over ℤ.
--
-- E = free (2, 3) (pivot (pivot [])) is the 2 × 3 matrix
--   [ 2 1 0 ]
--   [ 3 0 1 ]
-- with pivots in columns 1 and 2 (the last nonzero entry of each row).
-- The combination 5·row₀ + 7·row₁ = (31, 5, 7) shows its coefficients at
-- the pivot columns (`at-pivot`). E and E′ = free (2, 4) (pivot (pivot []))
-- differ, so by `unique` their row spaces differ.
module LinearAlgebra.ReducedEchelonExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.ReducedEchelon (CommutativeRing.isCommutativeRing ℤP.+-*-commutativeRing) (λ ())

E E′ : RREF 3 2
E = free (+ 2 ∷ + 3 ∷ []) (pivot (pivot []))
E′ = free (+ 2 ∷ + 4 ∷ []) (pivot (pivot []))

rows : row E zero zero ≡ + 2 × row E zero (suc zero) ≡ + 1 × row E zero (suc (suc zero)) ≡ + 0
rows = refl , refl , refl

pivots : pivot-column E zero ≡ suc zero × pivot-column E (suc zero) ≡ suc (suc zero)
pivots = refl , refl

c : Fin 2 → ℤ
c zero = + 5
c (suc zero) = + 7

combined : combination E c zero ≡ + 31 × combination E c (suc zero) ≡ + 5 × combination E c (suc (suc zero)) ≡ + 7
combined = refl , refl , refl

read-off : combination E c (pivot-column E (suc zero)) ≡ + 7
read-off = at-pivot E c (suc zero)

different : ¬ (E ⊑ E′ × E′ ⊑ E)
different (h , h′) with unique E E′ h h′
... | ()
