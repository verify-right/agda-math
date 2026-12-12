{-# OPTIONS --safe --without-K #-}
-- The law of U_A − U_B for independent uniform U_A, U_B.
--
-- For A, B in a finite abelian group, the pairs (a, b) ∈ A × B with
-- a − b = z, indexed by b (a = z + b), number
--   d(z) = #{b ∈ B : z + b ∈ A} = |B ∩ (A − z)| = |A ∩ (B + z)|
-- (`differences`, `differences-size`), and Σ_z d(z) = |A|·|B|
-- (`differences-total`). Hence P(U_A − U_B = z) = |A ∩ (B + z)|/(|A||B|).
-- Source: pfr 33488bf, PFR/Main.lean,
--   `IsUniform.measureReal_preimage_sub_zero` (the case z = 0; finite
--   counting counterpart for every z).
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Counting.DifferenceCount {n : ℕ} (G : Group n) where

open import Data.Nat.Base using (_*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; sum-permute)
open import Counting.FreeOrbits using ([_])
open import Counting.ProductInjection using (Subset; size; sum-scaleˡ; sum-scaleʳ)

open Group G using (_∙_; translate; comm; identityˡ; e)

private
  indicator-∧ : ∀ x y → [ x ] * [ y ] ≡ [ x ∧ y ]
  indicator-∧ false y = refl
  indicator-∧ true false = refl
  indicator-∧ true true = refl

  translate-sum : ∀ t (g : Fin n → ℕ) → sum (λ z → g (t ∙ z)) ≡ sum g
  translate-sum t g = sym (sum-permute g (translate t))

module _ (A B : Subset n) where

  differences : Fin n → ℕ
  differences z = sum (λ b → [ B b ] * [ A (z ∙ b) ])

  differences-size : ∀ z → differences z ≡ size (λ b → B b ∧ A (z ∙ b))
  differences-size z = sum-cong-≋ {n} (λ b → indicator-∧ (B b) (A (z ∙ b)))

  differences-total : sum differences ≡ size A * size B
  differences-total = begin
    sum (λ z → sum (λ b → [ B b ] * [ A (z ∙ b) ]))
      ≡⟨ ∑-comm {n} {n} (λ z b → [ B b ] * [ A (z ∙ b) ]) ⟩
    sum (λ b → sum (λ z → [ B b ] * [ A (z ∙ b) ]))
      ≡⟨ sum-cong-≋ {n} (λ b → trans (sum-scaleˡ [ B b ] (λ z → [ A (z ∙ b) ]))
           (cong ([ B b ] *_) (trans (sum-cong-≋ {n} (λ z → cong (λ u → [ A u ]) (comm z b))) (translate-sum b (λ u → [ A u ]))))) ⟩
    sum (λ b → [ B b ] * size A)
      ≡⟨ sum-scaleʳ (λ b → [ B b ]) (size A) ⟩
    size B * size A
      ≡⟨ ℕP.*-comm (size B) (size A) ⟩
    size A * size B ∎
    where open ≡-Reasoning

  -- z = 0: P(U_A = U_B) = |A ∩ B|/(|A||B|).
  differences-zero : differences e ≡ size (λ b → B b ∧ A b)
  differences-zero = trans (differences-size e) (sum-cong-≋ {n} (λ b → cong (λ u → [ B b ∧ A u ]) (identityˡ b)))
