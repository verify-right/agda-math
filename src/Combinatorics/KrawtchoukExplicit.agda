{-# OPTIONS --safe --without-K #-}
-- The explicit formula for Krawtchouk values:
--   K(A, m, B) = Σ_{j ≤ B} (−1)ʲ·C(A, j)·C(m, B − j)              (`explicit`),
-- the coefficient of z^B in (1 − z)^A (1 + z)^m. Proof by induction on A:
-- K(0, m, B) = C(m, B) (`K-ones-zero`, from `Probability.Krawtchouk.K-out`),
-- and `K-in` (K(A+1, m, B+1) = K(A, m, B+1) − K(A, m, B)) matches Pascal's
-- rule in C(A+1, j).
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes
-- (1977), Ch. 5 §7, eq. (53).
module Combinatorics.KrawtchoukExplicit where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≡ᵇ_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (choose)
open import Probability.Krawtchouk using (K; K-empty; K-zero; K-out; K-in)
open import Ring.IntegerSolver ZP.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; _:-_; :-_)
open ≡-Reasoning

-- K(0, m, B) = C(m, B).
K-ones-zero : ∀ m B → K 0 m B ≡ + choose m B
K-ones-zero zero zero = refl
K-ones-zero zero (suc B) = refl
K-ones-zero (suc m) zero = K-zero 0 (suc m)
K-ones-zero (suc m) (suc B) = trans (K-out m B) (trans (cong₂ _+_ (K-ones-zero m (suc B)) (K-ones-zero m B)) (trans (ZP.+-comm (+ choose m (suc B)) (+ choose m B)) (sym (ZP.pos-+ (choose m B) (choose m (suc B))))))

-- (−1)ʲ.
sgn : ℕ → ℤ
sgn zero = 1ℤ
sgn (suc j) = - sgn j

-- Σ_{j ≤ m} f j over ℤ.
up : ℕ → (ℕ → ℤ) → ℤ
up zero f = f 0
up (suc m) f = up m f + f (suc m)

E : ℕ → ℕ → ℕ → ℤ
E A m B = up B (λ j → sgn j * (+ choose A j * + choose m (B ∸ j)))

private
  up-cong : ∀ m {f g : ℕ → ℤ} → (∀ k → f k ≡ g k) → up m f ≡ up m g
  up-cong zero e = e 0
  up-cong (suc m) e = cong₂ _+_ (up-cong m e) (e (suc m))

  up-+ : ∀ m (f g : ℕ → ℤ) → up m (λ k → f k + g k) ≡ up m f + up m g
  up-+ zero f g = refl
  up-+ (suc m) f g = trans (cong (_+ (f (suc m) + g (suc m))) (up-+ m f g))
    (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl (up m f) (up m g) _ _)

  up-neg : ∀ m (f : ℕ → ℤ) → up m (λ k → - f k) ≡ - up m f
  up-neg zero f = refl
  up-neg (suc m) f = trans (cong (_+ - f (suc m)) (up-neg m f)) (sym (ZP.neg-distrib-+ (up m f) _))

  up-shift : ∀ m (f : ℕ → ℤ) → up (suc m) f ≡ f 0 + up m (λ k → f (suc k))
  up-shift zero f = refl
  up-shift (suc m) f = trans (cong (_+ f (suc (suc m))) (up-shift m f)) (ZP.+-assoc (f 0) _ _)

  pascal-split : ∀ A m B → E (suc A) m (suc B) ≡ E A m (suc B) - E A m B
  pascal-split A m B = begin
    up (suc B) (λ j → sgn j * (+ choose (suc A) j * c (suc B ∸ j)))
      ≡⟨ up-shift B _ ⟩
    sgn 0 * (+ 1 * c (suc B)) + up B (λ j → sgn (suc j) * (+ (choose A j ℕ.+ choose A (suc j)) * c (B ∸ j)))
      ≡⟨ cong (λ t → sgn 0 * (+ 1 * c (suc B)) + t) (trans (up-cong B (λ j → split j)) (up-+ B _ _)) ⟩
    sgn 0 * (+ 1 * c (suc B)) + (up B (λ j → - (sgn j * (+ choose A j * c (B ∸ j)))) + up B (λ j → sgn (suc j) * (+ choose A (suc j) * c (suc B ∸ suc j))))
      ≡⟨ cong (λ t → sgn 0 * (+ 1 * c (suc B)) + (t + up B (λ j → sgn (suc j) * (+ choose A (suc j) * c (suc B ∸ suc j))))) (up-neg B _) ⟩
    sgn 0 * (+ 1 * c (suc B)) + (- E A m B + up B (λ j → sgn (suc j) * (+ choose A (suc j) * c (suc B ∸ suc j))))
      ≡⟨ solve 3 (λ h e r → h :+ (:- e :+ r) := (h :+ r) :- e) refl (sgn 0 * (+ 1 * c (suc B))) (E A m B) _ ⟩
    (sgn 0 * (+ 1 * c (suc B)) + up B (λ j → sgn (suc j) * (+ choose A (suc j) * c (suc B ∸ suc j)))) - E A m B
      ≡⟨ cong (_- E A m B) (sym (up-shift B (λ j → sgn j * (+ choose A j * c (suc B ∸ j))))) ⟩
    E A m (suc B) - E A m B ∎
    where
    c : ℕ → ℤ
    c k = + choose m k
    split : ∀ j → sgn (suc j) * (+ (choose A j ℕ.+ choose A (suc j)) * c (B ∸ j))
                ≡ - (sgn j * (+ choose A j * c (B ∸ j))) + sgn (suc j) * (+ choose A (suc j) * c (suc B ∸ suc j))
    split j = trans (cong (λ t → sgn (suc j) * (t * c (B ∸ j))) (ZP.pos-+ (choose A j) _))
      (solve 4 (λ s a b x → (:- s) :* ((a :+ b) :* x) := :- (s :* (a :* x)) :+ (:- s) :* (b :* x)) refl (sgn j) (+ choose A j) (+ choose A (suc j)) (c (B ∸ j)))

  E-zero : ∀ A m → E A m 0 ≡ 1ℤ
  E-zero A m = refl

  E-ones-zero : ∀ m B → E 0 m B ≡ + choose m B
  E-ones-zero m zero = refl
  E-ones-zero m (suc B) = trans (up-shift B _) (trans (cong₂ _+_ head zeros) (ZP.+-identityʳ _))
    where
    head : sgn 0 * (+ choose 0 0 * + choose m (suc B)) ≡ + choose m (suc B)
    head = trans (ZP.*-identityˡ (1ℤ * + choose m (suc B))) (ZP.*-identityˡ (+ choose m (suc B)))
    zeros : up B (λ j → sgn (suc j) * (+ 0 * + choose m (B ∸ j))) ≡ 0ℤ
    zeros = trans (up-cong B (λ j → ZP.*-zeroʳ (sgn (suc j)))) (z B)
      where
      z : ∀ k → up k (λ _ → 0ℤ) ≡ 0ℤ
      z zero = refl
      z (suc k) = trans (ZP.+-identityʳ _) (z k)

explicit : ∀ A m B → K A m B ≡ E A m B
explicit zero m B = trans (K-ones-zero m B) (sym (E-ones-zero m B))
explicit (suc A) m zero = K-zero (suc A) m
explicit (suc A) m (suc B) = trans (K-in A m B) (trans (cong₂ _-_ (explicit A m (suc B)) (explicit A m B)) (sym (pascal-split A m B)))

private
  -- K(2, 3, 2) = C(3,2) − C(2,1)C(3,1) + C(2,2) = 3 − 6 + 1 = −2.
  _ : K 2 3 2 ≡ - (+ 2)
  _ = refl
