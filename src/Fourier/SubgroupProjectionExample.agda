{-# OPTIONS --safe --without-K #-}
-- ℤ/4, H = {0, 2}, w = 1/2, f = δ₀: Ā f = (1/2, 0, 1/2, 0),
-- Σ f² = 1, Σ (Ā f)² = 1/2, Σ (f − Ā f)² = 1/2.
module Fourier.SubgroupProjectionExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _*_; _-_)
import Data.Rational.Properties as ℚP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
import Data.Fin.Permutation as Perm
open import Data.Vec.Base using (_∷_; []; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fourier.CyclicGroup 3 using (cyclic)

h : Fin 2 → Fin 4
h 0F = 0F
h 1F = 2F

π : Fin 2 → Perm.Permutation 2 2
π 0F = Perm.id
π 1F = Perm.transpose 0F 1F

import Algebra.Bundles
open import Fourier.SubgroupProjection ℚP.+-*-commutativeRing cyclic h π
  (λ { 0F 0F → refl ; 0F 1F → refl ; 1F 0F → refl ; 1F 1F → refl })
  Perm.id (λ { 0F → refl ; 1F → refl })
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) using (sum)

f : Fin 4 → ℚ
f 0F = 1ℚ
f _ = 0ℚ

half : ℚ
half = + 1 / 2

P : Fin 4 → ℚ
P = Ā half refl f

averaged : tabulate P ≡ half ∷ 0ℚ ∷ half ∷ 0ℚ ∷ []
averaged = refl

drop : sum (λ x → (f x - P x) * (f x - P x)) ≡ half
drop = refl

identity = pythagoras half refl f
