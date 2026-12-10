{-# OPTIONS --safe --without-K #-}
-- Words of length 3 over {0, 1}: 8 in all, 4 starting with 0. Flipping
-- the first letter is a bijection carrying "starts with 1" to "starts
-- with 0", so both counts are 4.
module Counting.FiniteExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; _∷_; head)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Finite

flip : Fin 2 → Fin 2
flip zero = suc zero
flip (suc zero) = zero

flip-flip : ∀ a → flip (flip a) ≡ a
flip-flip zero = refl
flip-flip (suc zero) = refl

flip-head : Vec (Fin 2) 3 → Vec (Fin 2) 3
flip-head (a ∷ v) = flip a ∷ v

flip-head² : ∀ v → flip-head (flip-head v) ≡ v
flip-head² (zero ∷ v) = refl
flip-head² (suc zero ∷ v) = refl

all : size (vectors 2 3) ≡ 8
all = refl

zeros : count (vectors 2 3) (λ v → head v ≟ zero) ≡ 4
zeros = refl

ones≡zeros : count (vectors 2 3) (λ v → head v ≟ suc zero) ≡ count (vectors 2 3) (λ v → head v ≟ zero)
ones≡zeros = count-bijection (vectors 2 3) (λ v → head v ≟ suc zero) (λ v → head v ≟ zero) flip-head flip-head flip-head² flip-head²
  (λ { (zero ∷ v) → refl ; (suc zero ∷ v) → refl })
