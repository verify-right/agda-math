{-# OPTIONS --safe --without-K #-}
-- Bernstein certificates for two quadratics.
--   P(r) = r² − r on [0, 1]: b = (0, −1/2, 0), so −1/2 ≤ P ≤ 0 (true range [−1/4, 0]).
--   Q(r) = r² on [1, 3]: Q(1 + 2t) = 1 + 4t + 4t², b = (1, 3, 9), so 1 ≤ Q ≤ 9 (exact).
module Rational.BernsteinExample where

open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _≤_; _+_; _*_; _-_)
import Data.Rational.Properties as ℚP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Polynomial.Vector
open import Rational.Bernstein
open Generator using (coefficients)

P : Vec ℚ 3
P = 0ℚ ∷ -[1+ 0 ] / 1 ∷ 1ℚ ∷ []

bP : Vec ℚ 3
bP = 0ℚ ∷ -[1+ 0 ] / 2 ∷ 0ℚ ∷ []

generated-P : coefficients 2 0ℚ 1ℚ P ≡ bP
generated-P = refl

certified-P : Certifies 0ℚ 1ℚ P bP
certified-P = toWitness {a? = certifies? 0ℚ 1ℚ P bP} _

-- P(0 + (1 − 0)t) ≤ 0 and ≥ −1/2 for t ∈ [0, 1].
P-upper : ∀ {t} → 0ℚ ≤ t → t ≤ 1ℚ → _
P-upper = upper 0ℚ 1ℚ P bP certified-P {M = 0ℚ} (ℚP.≤-refl ∷ (toWitness {a? = -[1+ 0 ] / 2 ℚP.≤? 0ℚ} _) ∷ ℚP.≤-refl ∷ [])

P-lower : ∀ {t} → 0ℚ ≤ t → t ≤ 1ℚ → _
P-lower = lower 0ℚ 1ℚ P bP certified-P {m = -[1+ 0 ] / 2}
  (toWitness {a? = -[1+ 0 ] / 2 ℚP.≤? 0ℚ} _ ∷ ℚP.≤-refl ∷ toWitness {a? = -[1+ 0 ] / 2 ℚP.≤? 0ℚ} _ ∷ [])

Q : Vec ℚ 3
Q = 0ℚ ∷ 0ℚ ∷ 1ℚ ∷ []

bQ : Vec ℚ 3
bQ = 1ℚ ∷ + 3 / 1 ∷ + 9 / 1 ∷ []

generated-Q : coefficients 2 1ℚ (+ 3 / 1) Q ≡ bQ
generated-Q = refl

certified-Q : Certifies 1ℚ (+ 3 / 1) Q bQ
certified-Q = toWitness {a? = certifies? 1ℚ (+ 3 / 1) Q bQ} _

-- A wrong certificate is rejected.
open import Relation.Nullary.Decidable using (isYes)
open import Data.Bool.Base using (false)
rejected : isYes (certifies? 1ℚ (+ 3 / 1) Q (1ℚ ∷ + 2 / 1 ∷ + 9 / 1 ∷ [])) ≡ false
rejected = refl
