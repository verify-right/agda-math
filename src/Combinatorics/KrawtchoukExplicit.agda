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
import Data.Nat.Properties as NP
import Data.Sum.Base
open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (choose)
open import Probability.Krawtchouk using (K; K-empty; K-zero; K-out; K-in)
open import Ring.IntegerSolver ZP.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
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

------------------------------------------------------------------------
-- Swapping ones and zeros: K(m, A, B) = (−1)^B·K(A, m, B)        (`swap`).
-- Reverse the sum in `explicit` (j ↦ B − j) and use
-- (−1)^{B−j} = (−1)^B·(−1)^j for j ≤ B.

private
  up-cong≤ : ∀ m {f g : ℕ → ℤ} → (∀ k → k ℕ.≤ m → f k ≡ g k) → up m f ≡ up m g
  up-cong≤ zero e = e 0 ℕ.z≤n
  up-cong≤ (suc m) e = cong₂ _+_ (up-cong≤ m (λ k k≤m → e k (NP.m≤n⇒m≤1+n k≤m))) (e (suc m) NP.≤-refl)

  -- Σ_{j ≤ m} f(j) = Σ_{j ≤ m} f(m − j).
  up-reverse : ∀ m (f : ℕ → ℤ) → up m f ≡ up m (λ j → f (m ∸ j))
  up-reverse zero f = refl
  up-reverse (suc m) f = begin
    up (suc m) f
      ≡⟨ up-shift m f ⟩
    f 0 + up m (λ j → f (suc j))
      ≡⟨ cong (λ t → f 0 + t) (up-reverse m (λ j → f (suc j))) ⟩
    f 0 + up m (λ j → f (suc (m ∸ j)))
      ≡⟨ ZP.+-comm (f 0) _ ⟩
    up m (λ j → f (suc (m ∸ j))) + f 0
      ≡⟨ cong₂ _+_ (up-cong≤ m (λ j j≤m → cong f (sym (NP.+-∸-assoc 1 j≤m)))) (cong f (sym (NP.n∸n≡0 (suc m)))) ⟩
    up (suc m) (λ j → f (suc m ∸ j)) ∎

  sgn-+ : ∀ a b → sgn (a ℕ.+ b) ≡ sgn a * sgn b
  sgn-+ zero b = sym (ZP.*-identityˡ (sgn b))
  sgn-+ (suc a) b = trans (cong -_ (sgn-+ a b)) (ZP.neg-distribˡ-* (sgn a) (sgn b))

  sgn² : ∀ a → sgn a * sgn a ≡ 1ℤ
  sgn² zero = refl
  sgn² (suc a) = trans (solve 1 (λ s → (:- s) :* (:- s) := s :* s) refl (sgn a)) (sgn² a)

  -- (−1)^{B−j} = (−1)^B·(−1)^j for j ≤ B.
  sgn-∸ : ∀ B j → j ℕ.≤ B → sgn (B ∸ j) ≡ sgn B * sgn j
  sgn-∸ B j j≤B = begin
    sgn (B ∸ j)
      ≡⟨ sym (trans (cong (sgn (B ∸ j) *_) (sgn² j)) (ZP.*-identityʳ _)) ⟩
    sgn (B ∸ j) * (sgn j * sgn j)
      ≡⟨ sym (ZP.*-assoc (sgn (B ∸ j)) (sgn j) (sgn j)) ⟩
    sgn (B ∸ j) * sgn j * sgn j
      ≡⟨ cong (_* sgn j) (sym (sgn-+ (B ∸ j) j)) ⟩
    sgn (B ∸ j ℕ.+ j) * sgn j
      ≡⟨ cong (λ k → sgn k * sgn j) (NP.m∸n+n≡m j≤B) ⟩
    sgn B * sgn j ∎

swap : ∀ A m B → K m A B ≡ sgn B * K A m B
swap A m B = begin
  K m A B
    ≡⟨ explicit m A B ⟩
  up B (λ j → sgn j * (+ choose m j * + choose A (B ∸ j)))
    ≡⟨ up-reverse B _ ⟩
  up B (λ j → sgn (B ∸ j) * (+ choose m (B ∸ j) * + choose A (B ∸ (B ∸ j))))
    ≡⟨ up-cong≤ B term ⟩
  up B (λ j → sgn B * (sgn j * (+ choose A j * + choose m (B ∸ j))))
    ≡⟨ up-*ˡ B (sgn B) _ ⟩
  sgn B * E A m B
    ≡⟨ cong (sgn B *_) (sym (explicit A m B)) ⟩
  sgn B * K A m B ∎
  where
  up-*ˡ : ∀ k a (f : ℕ → ℤ) → up k (λ j → a * f j) ≡ a * up k f
  up-*ˡ zero a f = refl
  up-*ˡ (suc k) a f = trans (cong (_+ a * f (suc k)) (up-*ˡ k a f)) (sym (ZP.*-distribˡ-+ a (up k f) _))
  term : ∀ j → j ℕ.≤ B → sgn (B ∸ j) * (+ choose m (B ∸ j) * + choose A (B ∸ (B ∸ j)))
                          ≡ sgn B * (sgn j * (+ choose A j * + choose m (B ∸ j)))
  term j j≤B = trans (cong₂ (λ s k → s * (+ choose m (B ∸ j) * + choose A k)) (sgn-∸ B j j≤B) (NP.m∸[m∸n]≡n j≤B))
    (solve 4 (λ b s x y → (b :* s) :* (x :* y) := b :* (s :* (y :* x))) refl (sgn B) (sgn j) (+ choose m (B ∸ j)) (+ choose A j))

------------------------------------------------------------------------
-- Row sums: Σ_{B ≤ A+m} K(A, m, B) = 2ᵐ·[A = 0]   (`row-sum-zero`, `row-sum-suc`),
-- the value of (1 − z)^A (1 + z)^m at z = 1. K(A, m, B) = 0 for B > A + m
-- (`K-vanish`), and for A + 1 the sum telescopes by `K-in`.

private
  choose-above : ∀ n k → n ℕ.< k → choose n k ≡ 0
  choose-above zero (suc k) _ = refl
  choose-above (suc n) (suc k) (ℕ.s≤s n<k) = cong₂ ℕ._+_ (choose-above n k n<k) (choose-above n (suc k) (NP.m<n⇒m<1+n n<k))

  up-zero≤ : ∀ m (f : ℕ → ℤ) → (∀ k → k ℕ.≤ m → f k ≡ 0ℤ) → up m f ≡ 0ℤ
  up-zero≤ zero f z = z 0 ℕ.z≤n
  up-zero≤ (suc m) f z = trans (cong₂ _+_ (up-zero≤ m f (λ k k≤m → z k (NP.m≤n⇒m≤1+n k≤m))) (z (suc m) NP.≤-refl)) refl

K-vanish : ∀ A m B → A ℕ.+ m ℕ.< B → K A m B ≡ 0ℤ
K-vanish A m B lt = trans (explicit A m B) (up-zero≤ B _ term)
  where
  term : ∀ j → j ℕ.≤ B → sgn j * (+ choose A j * + choose m (B ∸ j)) ≡ 0ℤ
  term j j≤B with NP.≤-<-connex j A
  ... | Data.Sum.Base.inj₂ A<j = trans (cong (λ c → sgn j * (+ c * + choose m (B ∸ j))) (choose-above A j A<j)) (ZP.*-zeroʳ (sgn j))
  ... | Data.Sum.Base.inj₁ j≤A = trans (cong (λ c → sgn j * (+ choose A j * + c)) (choose-above m (B ∸ j) m<)) (trans (cong (sgn j *_) (ZP.*-zeroʳ (+ choose A j))) (ZP.*-zeroʳ (sgn j)))
    where
    m< : m ℕ.< B ∸ j
    m< = NP.+-cancelˡ-< j m (B ∸ j) (subst (j ℕ.+ m ℕ.<_) (sym (NP.m+[n∸m]≡n j≤B)) (NP.≤-<-trans (NP.+-monoˡ-≤ m j≤A) lt))

private
  -- Σ_{j ≤ m} f(j+1) = Σ_{j ≤ m} f(j) + f(m+1) − f(0).
  tele : ∀ m (f : ℕ → ℤ) → up m (λ j → f (suc j)) ≡ up m f + f (suc m) - f 0
  tele m f = begin
    up m (λ j → f (suc j))
      ≡⟨ solve 2 (λ a t → t := a :+ t :- a) refl (f 0) _ ⟩
    f 0 + up m (λ j → f (suc j)) - f 0
      ≡⟨ cong (_- f 0) (sym (up-shift m f)) ⟩
    up m f + f (suc m) - f 0 ∎

  up-- : ∀ m (f g : ℕ → ℤ) → up m (λ k → f k - g k) ≡ up m f - up m g
  up-- zero f g = refl
  up-- (suc m) f g = trans (cong (_+ (f (suc m) - g (suc m))) (up-- m f g))
    (solve 4 (λ a b c d → (a :- b) :+ (c :- d) := (a :+ c) :- (b :+ d)) refl (up m f) (up m g) _ _)

-- Σ_{B ≤ m} C(m, B) = 2ᵐ.
binomial-sum : ∀ m → up m (λ B → + choose m B) ≡ + (2 ℕ.^ m)
binomial-sum zero = refl
binomial-sum (suc m) = begin
  up (suc m) (λ B → + choose (suc m) B)
    ≡⟨ up-shift m _ ⟩
  1ℤ + up m (λ B → + (choose m B ℕ.+ choose m (suc B)))
    ≡⟨ cong (λ t → 1ℤ + t) (trans (up-cong m (λ B → ZP.pos-+ (choose m B) (choose m (suc B)))) (up-+ m _ _)) ⟩
  1ℤ + (S + up m (λ B → + choose m (suc B)))
    ≡⟨ cong (λ t → 1ℤ + (S + t)) (tele m (λ B → + choose m B)) ⟩
  1ℤ + (S + (S + + choose m (suc m) - 1ℤ))
    ≡⟨ cong (λ c → 1ℤ + (S + (S + + c - 1ℤ))) (choose-above m (suc m) (NP.n<1+n m)) ⟩
  1ℤ + (S + (S + 0ℤ - 1ℤ))
    ≡⟨ cong (λ t → 1ℤ + (S + (t - 1ℤ))) (ZP.+-identityʳ S) ⟩
  1ℤ + (S + (S - 1ℤ))
    ≡⟨ solve 2 (λ o s → o :+ (s :+ (s :- o)) := s :+ s) refl 1ℤ S ⟩
  S + S
    ≡⟨ cong (λ t → t + t) (binomial-sum m) ⟩
  + (2 ℕ.^ m) + + (2 ℕ.^ m)
    ≡⟨ sym (ZP.pos-+ (2 ℕ.^ m) (2 ℕ.^ m)) ⟩
  + (2 ℕ.^ m ℕ.+ 2 ℕ.^ m)
    ≡⟨ cong +_ (cong (2 ℕ.^ m ℕ.+_) (sym (NP.+-identityʳ (2 ℕ.^ m)))) ⟩
  + (2 ℕ.^ suc m) ∎
  where S = up m (λ B → + choose m B)

row-sum-zero : ∀ m → up m (K 0 m) ≡ + (2 ℕ.^ m)
row-sum-zero m = trans (up-cong m (K-ones-zero m)) (binomial-sum m)

row-sum-suc : ∀ A m → up (suc A ℕ.+ m) (K (suc A) m) ≡ 0ℤ
row-sum-suc A m = begin
  up (suc (A ℕ.+ m)) (K (suc A) m)
    ≡⟨ up-shift (A ℕ.+ m) _ ⟩
  K (suc A) m 0 + up (A ℕ.+ m) (λ B → K (suc A) m (suc B))
    ≡⟨ cong₂ _+_ (K-zero (suc A) m) (trans (up-cong (A ℕ.+ m) (K-in A m)) (up-- (A ℕ.+ m) _ _)) ⟩
  1ℤ + (up (A ℕ.+ m) (λ B → K A m (suc B)) - S)
    ≡⟨ cong (λ t → 1ℤ + (t - S)) (tele (A ℕ.+ m) (K A m)) ⟩
  1ℤ + (S + K A m (suc (A ℕ.+ m)) - K A m 0 - S)
    ≡⟨ cong₂ (λ u v → 1ℤ + (S + u - v - S)) (K-vanish A m (suc (A ℕ.+ m)) NP.≤-refl) (K-zero A m) ⟩
  1ℤ + (S + 0ℤ - 1ℤ - S)
    ≡⟨ cong (λ t → 1ℤ + (t - 1ℤ - S)) (ZP.+-identityʳ S) ⟩
  1ℤ + (S - 1ℤ - S)
    ≡⟨ solve 2 (λ o s → o :+ (s :- o :- s) := s :- s) refl 1ℤ S ⟩
  S - S
    ≡⟨ ZP.+-inverseʳ S ⟩
  0ℤ ∎
  where S = up (A ℕ.+ m) (K A m)
