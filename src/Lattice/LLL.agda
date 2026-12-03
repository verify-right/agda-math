{-# OPTIONS --safe --without-K #-}
-- The Lenstra–Lenstra–Lovász conditions for integer bases (rows of an
-- integer matrix), with δ = 3/4, a decision procedure for them, and a
-- reduction loop whose steps are certified unimodular row operations.
--
-- The loop runs for a given number of steps (fuel). Its result always
-- carries a row equivalence U·B = C, so C spans the same lattice as B.
-- It reports `reduced p` with a proof p that C is LLL-reduced, or
-- `out-of-fuel`. Termination of the loop without fuel is not proved
-- here: it needs the decrease of the LLL potential under swaps.
module Lattice.LLL where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; ½; _/_; _≤_; ∣_∣; round)
import Data.Rational.Properties as QP
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_; ¬?; decidable-stable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Equivalence ZP.+-*-commutativeRing
open import Matrix.Block ZP.+-*-commutativeRing using (rows)
open import Integer.Operations using (eliminate-pair; swap-pair)
open import Lattice.Rational using (gram-schmidt; μ; ⟨_,_⟩; embed)

module _ {k n : ℕ} (B : Matrix k n) where

  -- ‖b*ᵢ‖² and μᵢⱼ of the rows of B, over ℚ.
  norm² : Fin k → ℚ
  norm² i = ⟨ gram-schmidt (embed B) i , gram-schmidt (embed B) i ⟩

  coeff : Fin k → Fin k → ℚ
  coeff = μ (embed B)

  ¾ : ℚ
  ¾ = + 3 / 4

  -- |μᵢⱼ| ≤ ½ for j < i.
  SizeReduced : Set
  SizeReduced = ∀ i j → toℕ j ℕ.< toℕ i → ∣ coeff i j ∣ ≤ ½

  -- ¾‖b*ᵢ‖² ≤ ‖b*ᵢ₊₁‖² + μ²ᵢ₊₁,ᵢ‖b*ᵢ‖².
  Lovász : Set
  Lovász = ∀ i j → toℕ j ≡ suc (toℕ i) → ¾ ℚ.* norm² i ≤ norm² j ℚ.+ coeff j i ℚ.* coeff j i ℚ.* norm² i

  IsLLL : Set
  IsLLL = SizeReduced × Lovász

  -- Violations, which the loop repairs.
  SizeViolation : Fin k → Fin k → Set
  SizeViolation i j = toℕ j ℕ.< toℕ i × ¬ (∣ coeff i j ∣ ≤ ½)

  LovászViolation : Fin k → Fin k → Set
  LovászViolation i j = toℕ j ≡ suc (toℕ i) × ¬ (¾ ℚ.* norm² i ≤ norm² j ℚ.+ coeff j i ℚ.* coeff j i ℚ.* norm² i)

  size-violation? : Dec (∃₂ SizeViolation)
  size-violation? = FP.any? (λ i → FP.any? (λ j → (toℕ j NP.<? toℕ i) ×? ¬? (∣ coeff i j ∣ QP.≤? ½)))

  lovász-violation? : Dec (∃₂ LovászViolation)
  lovász-violation? = FP.any? (λ i → FP.any? (λ j →
    (toℕ j NP.≟ suc (toℕ i)) ×? ¬? (¾ ℚ.* norm² i QP.≤? norm² j ℚ.+ coeff j i ℚ.* coeff j i ℚ.* norm² i)))

  -- No violation means LLL-reduced.
  no-violation : ¬ ∃₂ SizeViolation → ¬ ∃₂ LovászViolation → IsLLL
  no-violation ns nl =
    (λ i j j<i → decidable-stable (∣ coeff i j ∣ QP.≤? ½) (λ bad → ns (i , j , j<i , bad))) ,
    (λ i j j≡ → decidable-stable (_ QP.≤? _) (λ bad → nl (i , j , j≡ , bad)))

  is-lll? : Dec IsLLL
  is-lll? with size-violation? | lovász-violation?
  ... | no ns | no nl = yes (no-violation ns nl)
  ... | yes (i , j , j<i , bad) | _ = no (λ p → bad (proj₁ p i j j<i))
  ... | no _ | yes (i , j , j≡ , bad) = no (λ p → bad (proj₂ p i j j≡))

------------------------------------------------------------------------
-- Steps.

private
  <⇒≢ : ∀ {k} {i j : Fin k} → toℕ j ℕ.< toℕ i → j ≢ i
  <⇒≢ j<i refl = NP.<-irrefl refl j<i

  suc⇒≢ : ∀ {k} {i j : Fin k} → toℕ j ≡ suc (toℕ i) → i ≢ j
  suc⇒≢ e refl = NP.<-irrefl e (NP.n<1+n _)

-- rowᵢ ← rowᵢ − round(μᵢⱼ)·rowⱼ.
size-step : ∀ {k n} (B : Matrix k n) i j → toℕ j ℕ.< toℕ i → RowOp k
size-step B i j j<i = block-row (eliminate-pair (round (coeff B i j))) {j} {i} (<⇒≢ j<i)

-- Exchange rows i and j = i + 1.
swap-step : ∀ {k} i j → toℕ j ≡ suc (toℕ i) → RowOp k
swap-step i j e = block-row swap-pair {i} {j} (suc⇒≢ e)

data Status {k n} (C : Matrix k n) : Set where
  reduced : IsLLL C → Status C
  out-of-fuel : Status C

record Result {k n} (B : Matrix k n) : Set where
  field
    basis : Matrix k n
    row-equivalent : RowEquivalent B basis
    status : Status basis
open Result public

private
  continue : ∀ {k n} {B : Matrix k n} (op : RowOp k) → Result (RowOp.act op B) → Result B
  continue op R = record
    { basis = basis R
    ; row-equivalent = row-trans (row-step op row-refl) (row-equivalent R)
    ; status = status R }

-- Repair the first violation found, at most `fuel` times. Size
-- violations are repaired before Lovász violations.
lll : ∀ {k n} → ℕ → (B : Matrix k n) → Result B
lll fuel B with size-violation? B
lll fuel B | yes (i , j , j<i , _) = step fuel
  where
  step : ℕ → Result B
  step zero = record { basis = B ; row-equivalent = row-refl ; status = out-of-fuel }
  step (suc f) = continue op (lll f (RowOp.act op B))
    where op = size-step B i j j<i
lll fuel B | no ns with lovász-violation? B
lll fuel B | no ns | yes (i , j , e , _) = step fuel
  where
  step : ℕ → Result B
  step zero = record { basis = B ; row-equivalent = row-refl ; status = out-of-fuel }
  step (suc f) = continue op (lll f (RowOp.act op B))
    where op = swap-step i j e
lll fuel B | no ns | no nl = record { basis = B ; row-equivalent = row-refl ; status = reduced (no-violation B ns nl) }
