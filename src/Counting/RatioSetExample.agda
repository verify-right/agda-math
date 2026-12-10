{-# OPTIONS --safe --without-K #-}
-- K = F = 𝔽₃ and U = V = K: the ratio set is K∖0, of size 2, and the
-- bound reads 2·2 ≤ 2·2 (`size`, `bound`).
module Counting.RatioSetExample where

open import Data.Nat.Base using (_≤_)
import Data.Nat.Base
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
open import Counting.FreeOrbits using ([_])

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open CommutativeRing 𝔽₃ using (_*_)

inverse : ∀ y → ¬ y ≡ 0F → ∃ λ z → y * z ≡ 1F
inverse 0F ne = ⊥-elim (ne refl)
inverse 1F _ = 1F , refl
inverse 2F _ = 2F , refl

open import Counting.RatioSet (CommutativeRing.isCommutativeRing 𝔽₃) inverse

nonzero : Fin 2 → Fin 3
nonzero 0F = 1F
nonzero 1F = 2F

injective : ∀ {g g′} → nonzero g ≡ nonzero g′ → g ≡ g′
injective {0F} {0F} _ = refl
injective {0F} {1F} ()
injective {1F} {0F} ()
injective {1F} {1F} _ = refl

-- c·u for nonzero c, u, as an index.
scale : Fin 2 → Fin 2 → Fin 2
scale 0F i = i
scale 1F 0F = 1F
scale 1F 1F = 0F

correct : ∀ g i → nonzero (scale g i) ≡ nonzero g * nonzero i
correct 0F 0F = refl
correct 0F 1F = refl
correct 1F 0F = refl
correct 1F 1F = refl

positive : ∀ j → ¬ nonzero j ≡ 0F
positive 0F ()
positive 1F ()

size : sum (λ y → [ in-R (λ x → x) (λ x → x) nonzero injective nonzero nonzero positive scale correct scale correct y ]) ≡ 2
size = refl

bound : 2 Data.Nat.Base.* 2 ≤ 2 Data.Nat.Base.* 2
bound = ratio-bound (λ x → x) (λ x → x) nonzero injective nonzero nonzero positive scale correct scale correct
