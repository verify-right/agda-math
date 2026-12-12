{-# OPTIONS --safe --without-K #-}

-- Over ℚ with the cone 0 ≤ x: the certificate 1 · (x − 1)² proves that
-- x² − 2x + 1 ≥ 0 for every rational x.
module Certificate.SumOfSquaresExample where

open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; -_; NonNegative; nonNegative; nonPositive)
open import Data.Rational.Properties as ℚP using (+-*-commutativeRing)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Polynomial.Dense +-*-commutativeRing using (Poly; con; _▹_; eval)
open import Certificate.SumOfSquares +-*-commutativeRing

private
  square : ∀ x → 0ℚ ≤ x ℚ.* x
  square x with ℚP.≤-total 0ℚ x
  ... | inj₁ x≥0 = ℚP.nonNegative⁻¹ _ {{ℚP.nonNeg*nonNeg⇒nonNeg x {{nonNegative x≥0}} x {{nonNegative x≥0}}}}
  ... | inj₂ x≤0 = ℚP.nonNegative⁻¹ _ {{ℚP.nonPos*nonPos⇒nonNeg x {{nonPositive x≤0}} x {{nonPositive x≤0}}}}

  plus : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x ℚ.+ y
  plus {x} {y} px py = ℚP.nonNegative⁻¹ _ {{ℚP.nonNeg+nonNeg⇒nonNeg x {{nonNegative px}} y {{nonNegative py}}}}

  times : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x ℚ.* y
  times {x} {y} px py = ℚP.nonNegative⁻¹ _ {{ℚP.nonNeg*nonNeg⇒nonNeg x {{nonNegative px}} y {{nonNegative py}}}}

nonneg : Cone _
nonneg = record
  { NonNeg = 0ℚ ≤_
  ; resp = λ eq p → subst (0ℚ ≤_) eq p
  ; +-closed = plus ; *-closed = times ; square = square
  ; zero-nonneg = ℚP.≤-refl }

-- x² − 2x + 1 = 1 · (x − 1)².
cert₁ : Certificate nonneg
cert₁ = (1ℚ , _ , (- 1ℚ ▹ con 1ℚ)) ∷ []

p₁ : Poly _
p₁ = 1ℚ ▹ (- (1ℚ ℚ.+ 1ℚ)) ▹ con 1ℚ

p₁-nonneg : ∀ x → 0ℚ ≤ eval p₁ x
p₁-nonneg = certified nonneg cert₁ (ℚP.nonNegative⁻¹ 1ℚ ∷ []) p₁ refl
