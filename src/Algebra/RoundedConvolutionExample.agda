{-# OPTIONS --safe --without-K #-}
-- h = (½, ½) with lower approximation H = (½, ¼) (e₀ = ¼ on the prefix
-- of length 2), squared by the tree node leaf leaf without rounding
-- (r = 0). Exact prefix (¼, ½), approximate prefix (¼, ¼ + ⅛): the prefix
-- error is ⅛ + ⅛ = ¼ ≤ bound = ¼ + ¼ + 0 = ½.
module Algebra.RoundedConvolutionExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _/_; _≤_; _-_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Probability.Rational using (ordered)
open import Algebra.RoundedConvolution QP.+-*-commutativeRing ordered
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.RangeSum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)

h H : ℕ → ℚ
h 0 = ½
h 1 = ½
h _ = 0ℚ
H 0 = ½
H 1 = + 1 / 4
H _ = 0ℚ

identity : Rounding 2 0ℚ
identity = record
  { ρ = λ x → x
  ; nonneg = λ x h → h
  ; below = λ x _ j → QP.≤-refl
  ; loss = λ x _ → QP.≤-reflexive (cancel x) }
  where
  cancel : ∀ (x : ℕ → ℚ) → sum 2 (λ j → x j - x j) ≡ 0ℚ
  cancel x = Relation.Binary.PropositionalEquality.cong₂ (λ a b → a Data.Rational.Base.+ (b Data.Rational.Base.+ 0ℚ))
    (QP.+-inverseʳ (x 0)) (QP.+-inverseʳ (x 1))
    where import Relation.Binary.PropositionalEquality
          import Data.Rational.Base

open import Algebra.TruncatedConvolution QP.+-*-commutativeRing ordered using (conv)

square : Tree
square = node leaf leaf

exact-prefix : conv h h 1 ≡ ½
exact-prefix = refl

approx-prefix : conv H H 1 ≡ + 1 / 4
approx-prefix = refl

error-value : sum 2 (λ j → conv h h j - conv H H j) ≡ + 1 / 4
error-value = refl

private
  ok : ∀ {x y : ℚ} → True (x QP.≤? y) → x ≤ y
  ok t = toWitness t

  h≥0 : ∀ j → 0ℚ ≤ h j
  h≥0 0 = ok _
  h≥0 1 = ok _
  h≥0 (suc (suc j)) = QP.≤-refl

  H≥0 : ∀ j → 0ℚ ≤ H j
  H≥0 0 = ok _
  H≥0 1 = ok _
  H≥0 (suc (suc j)) = QP.≤-refl

  H≤h : ∀ j → H j ≤ h j
  H≤h 0 = QP.≤-refl
  H≤h 1 = ok _
  H≤h (suc (suc j)) = QP.≤-refl

  h≤1 : sum 2 h ≤ 1ℚ
  h≤1 = ok _

  e₀-ok : sum 2 (λ j → h j - H j) ≤ + 1 / 4
  e₀-ok = ok _

-- The theorem applied to the squaring tree: prefix error ≤ ½.
squared-error : sum 2 (λ j → exact identity h H h≥0 H≥0 H≤h h≤1 e₀-ok square j
                          - approx identity h H h≥0 H≥0 H≤h h≤1 e₀-ok square j) ≤ ½
squared-error = error identity h H h≥0 H≥0 H≤h h≤1 e₀-ok square
