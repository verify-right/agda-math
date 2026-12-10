{-# OPTIONS --safe --without-K #-}
-- The floor of a rational number.
--
-- stdlib defines floor p = ↥p / ↧p but states no inequalities for it.
-- With the embedding `int : ℤ → ℚ` (denominator 1):
--   int ⌊p⌋ ≤ p < int (⌊p⌋ + 1)                    (`floor-≤`, `floor->`),
-- from integer division with remainder, ↥p = r + ⌊p⌋·↧p with 0 ≤ r < ↧p
-- (stdlib `Data.Integer.DivMod`); int (z + 1) = int z + 1 (`int-suc`). These
-- are the facts needed to round
-- coefficients down to a grid 1/S with error below 1/S.
module Rational.Floor where

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as ℕP
open import Data.Nat.Coprimality using (1-coprimeTo)
import Data.Nat.Coprimality
open import Data.Integer.Base as ℤ using (ℤ; +_; _◃_)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; a≡a%ℕn+[a/ℕn]*n; [n/ℕd]*d≤n; n%ℕd<d)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Rational.Base as ℚ using (ℚ; mkℚ; ↥_; ↧_; ↧ₙ_; floor; _≤_; _<_; *≤*; *<*)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Data.Sign.Base using () renaming (+ to plus)

-- z / 1.
int : ℤ → ℚ
int z = mkℚ z 0 (Data.Nat.Coprimality.sym (1-coprimeTo ℤ.∣ z ∣))

-- ⌊p⌋ is division by the (positive) denominator.
floor-div : ∀ p → floor p ≡ ↥ p /ℕ ↧ₙ p
floor-div p@(mkℚ n d c) = ZP.*-identityˡ (n /ℕ suc d)

floor-≤ : ∀ p → int (floor p) ≤ p
floor-≤ p@(mkℚ n d c) = *≤* (subst₂ ℤ._≤_ (cong (ℤ._* + suc d) (sym (floor-div p))) (sym (ZP.*-identityʳ n)) ([n/ℕd]*d≤n n (suc d)))

floor-> : ∀ p → p < int (floor p ℤ.+ + 1)
floor-> p@(mkℚ n d c) = *<* (subst₂ ℤ._<_ (sym (ZP.*-identityʳ n)) (sym (trans (cong (λ q → (q ℤ.+ + 1) ℤ.* + suc d) (floor-div p)) refl)) bound)
  where
  q = n /ℕ suc d
  r = n %ℕ suc d
  split : n ≡ + r ℤ.+ q ℤ.* + suc d
  split = a≡a%ℕn+[a/ℕn]*n n (suc d)
  bound : n ℤ.< (q ℤ.+ + 1) ℤ.* + suc d
  bound = subst₂ ℤ._<_ (sym split) (arith q (+ suc d))
    (ZP.+-monoˡ-< (q ℤ.* + suc d) (ℤ.+<+ (n%ℕd<d n (suc d))))
    where
    arith : ∀ q d → d ℤ.+ q ℤ.* d ≡ (q ℤ.+ + 1) ℤ.* d
    arith = solve-∀

-- The embedding is additive on z + 1.
int-suc : ∀ z → int (z ℤ.+ + 1) ≡ int z ℚ.+ ℚ.1ℚ
int-suc z = QP.toℚᵘ-injective (ℚᵘ.≃-trans (ℚᵘ.*≡* (arith z)) (ℚᵘ.≃-sym (QP.toℚᵘ-homo-+ (int z) ℚ.1ℚ)))
  where
  import Data.Rational.Properties as QP
  import Data.Rational.Unnormalised.Base as ℚᵘ
  import Data.Rational.Unnormalised.Properties as ℚᵘ using (≃-trans; ≃-sym)
  arith : ∀ z → (z ℤ.+ + 1) ℤ.* + 1 ≡ (z ℤ.* + 1 ℤ.+ + 1 ℤ.* + 1) ℤ.* + 1
  arith = solve-∀
