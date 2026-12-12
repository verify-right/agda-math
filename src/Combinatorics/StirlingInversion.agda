{-# OPTIONS --safe --without-K #-}
-- Stirling inversion: the matrices of Stirling numbers of the second kind
-- S(n, j) and signed first kind s(j, k) are mutually inverse,
--   Σ_{j ≤ n} S(n, j)·s(j, k) = [n = k]                          (`inversion`).
-- Proof: put M(n, k) = Σ_j S(n, j)·s(j, k). The recurrences
--   S(n+1, j+1) = S(n, j) + (j+1)·S(n, j+1),
--   s(j+1, k)   = s(j, k−1) − j·s(j, k)        (s(j, −1) = 0)
-- make the j-weighted terms cancel, leaving M(n+1, 0) = 0 and
-- M(n+1, k+1) = M(n, k); and M(0, k) = s(0, k) = [0 = k].
-- No coefficient uniqueness for polynomials is needed.
-- Reference: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., §1.9
-- (Proposition 1.9.1 and the inverse-matrix remark); OEIS A008275.
module Combinatorics.StirlingInversion where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; _-_)
open import Data.Integer.Base using () renaming (_+_ to _⊕_; _*_ to _⊛_)
import Data.Integer.Properties as ZP
open import Ring.IntegerSolver ZP.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; _:-_)
open import Relation.Binary.PropositionalEquality
open import Combinatorics.Stirling ZP.+-*-commutativeRing using (S; up)
open ≡-Reasoning

-- Signed Stirling numbers of the first kind.
s : ℕ → ℕ → ℤ
s zero zero = 1ℤ
s zero (suc k) = 0ℤ
s (suc j) zero = 0ℤ
s (suc j) (suc k) = s j k - (+ j) ⊛ s j (suc k)

-- s(j, k − 1), with s(j, −1) = 0.
s↓ : ℕ → ℕ → ℤ
s↓ j zero = 0ℤ
s↓ j (suc k) = s j k

[_≟_] : ℕ → ℕ → ℤ
[ zero ≟ zero ] = 1ℤ
[ zero ≟ suc k ] = 0ℤ
[ suc n ≟ zero ] = 0ℤ
[ suc n ≟ suc k ] = [ n ≟ k ]

M : ℕ → ℕ → ℤ
M n k = up n (λ j → (+ S n j) ⊛ s j k)

private
  up-cong : ∀ m {f g : ℕ → ℤ} → (∀ k → f k ≡ g k) → up m f ≡ up m g
  up-cong zero e = e 0
  up-cong (suc m) e = cong₂ _⊕_ (up-cong m e) (e (suc m))

  up-- : ∀ m (f g : ℕ → ℤ) → up m (λ k → f k - g k) ≡ up m f - up m g
  up-- zero f g = refl
  up-- (suc m) f g = trans (cong (_⊕ (f (suc m) - g (suc m))) (up-- m f g))
    (solve 4 (λ a b c d → (a :- b) :+ (c :- d) := (a :+ c) :- (b :+ d)) refl (up m f) (up m g) _ _)

  up-+ : ∀ m (f g : ℕ → ℤ) → up m (λ k → f k ⊕ g k) ≡ up m f ⊕ up m g
  up-+ zero f g = refl
  up-+ (suc m) f g = trans (cong (_⊕ (f (suc m) ⊕ g (suc m))) (up-+ m f g))
    (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl (up m f) (up m g) _ _)

  up-shift : ∀ m (f : ℕ → ℤ) → up (suc m) f ≡ f 0 ⊕ up m (λ k → f (suc k))
  up-shift zero f = refl
  up-shift (suc m) f = trans (cong (_⊕ f (suc (suc m))) (up-shift m f)) (ZP.+-assoc (f 0) _ _)

  S-vanish : ∀ n k → n ℕ.< k → S n k ≡ 0
  S-vanish zero (suc k) _ = refl
  S-vanish (suc n) (suc k) (ℕ.s≤s n<k) = cong₂ ℕ._+_ (S-vanish n k n<k)
    (trans (cong (suc k ℕ.*_) (S-vanish n (suc k) (ℕP.m<n⇒m<1+n n<k))) (ℕP.*-zeroʳ (suc k)))

  -- s(j+1, k) = s(j, k−1) − j·s(j, k), uniformly in k.
  s-step : ∀ j k → s (suc j) k ≡ s↓ j k - (+ j) ⊛ s j k
  s-step j (suc k) = refl
  s-step zero zero = refl
  s-step (suc j) zero = sym (trans (cong (λ t → 0ℤ - t) (ZP.*-zeroʳ (+ suc j))) refl)

  -- Σ_{j ≤ n} S(n, j)·s(j, k−1) = M(n, k−1) (or 0 for k = 0).
  M↓ : ℕ → ℕ → ℤ
  M↓ n zero = 0ℤ
  M↓ n (suc k) = M n k

  up-zero : ∀ m → up m (λ _ → 0ℤ) ≡ 0ℤ
  up-zero zero = refl
  up-zero (suc m) = cong (_⊕ 0ℤ) (up-zero m)

  first : ∀ n k → up n (λ j → (+ S n j) ⊛ s↓ j k) ≡ M↓ n k
  first n zero = trans (up-cong n (λ j → ZP.*-zeroʳ (+ S n j))) (up-zero n)
  first n (suc k) = refl

step : ∀ n k → M (suc n) k ≡ M↓ n k
step n k = begin
  up (suc n) (λ j → (+ S (suc n) j) ⊛ s j k)
    ≡⟨ up-shift n _ ⟩
  0ℤ ⊕ up n (λ j → (+ S (suc n) (suc j)) ⊛ s (suc j) k)
    ≡⟨ ZP.+-identityˡ _ ⟩
  up n (λ j → (+ S (suc n) (suc j)) ⊛ s (suc j) k)
    ≡⟨ up-cong n (λ j → split j) ⟩
  up n (λ j → ((+ S n j) ⊛ s↓ j k - W j) ⊕ W′ j)
    ≡⟨ trans (up-+ n _ _) (cong (_⊕ up n W′) (up-- n _ _)) ⟩
  (up n (λ j → (+ S n j) ⊛ s↓ j k) - up n W) ⊕ up n W′
    ≡⟨ cong (λ t → (up n (λ j → (+ S n j) ⊛ s↓ j k) - up n W) ⊕ t) W′-shift ⟩
  (up n (λ j → (+ S n j) ⊛ s↓ j k) - up n W) ⊕ up n W
    ≡⟨ solve 2 (λ a b → (a :- b) :+ b := a) refl _ (up n W) ⟩
  up n (λ j → (+ S n j) ⊛ s↓ j k)
    ≡⟨ first n k ⟩
  M↓ n k ∎
  where
  W : ℕ → ℤ
  W j = (+ j) ⊛ ((+ S n j) ⊛ s j k)
  W′ : ℕ → ℤ
  W′ j = W (suc j)
  split : ∀ j → (+ S (suc n) (suc j)) ⊛ s (suc j) k ≡ ((+ S n j) ⊛ s↓ j k - W j) ⊕ W′ j
  split j = begin
    (+ (S n j ℕ.+ suc j ℕ.* S n (suc j))) ⊛ s (suc j) k
      ≡⟨ cong₂ _⊛_ (trans (ZP.pos-+ (S n j) _) (cong (+ S n j ⊕_) (ZP.pos-* (suc j) (S n (suc j))))) (s-step j k) ⟩
    (+ S n j ⊕ (+ suc j) ⊛ (+ S n (suc j))) ⊛ (s↓ j k - (+ j) ⊛ s j k)
      ≡⟨ solve 6 (λ a b c d e f → (a :+ b :* c) :* (d :- e :* f) := ((a :* d) :- e :* (a :* f)) :+ b :* (c :* (d :- e :* f))) refl
           (+ S n j) (+ suc j) (+ S n (suc j)) (s↓ j k) (+ j) (s j k) ⟩
    ((+ S n j) ⊛ s↓ j k - W j) ⊕ (+ suc j) ⊛ ((+ S n (suc j)) ⊛ (s↓ j k - (+ j) ⊛ s j k))
      ≡⟨ cong (λ t → ((+ S n j) ⊛ s↓ j k - W j) ⊕ (+ suc j) ⊛ ((+ S n (suc j)) ⊛ t)) (sym (s-step j k)) ⟩
    ((+ S n j) ⊛ s↓ j k - W j) ⊕ W′ j ∎
  -- Σ_{j<n} W(j+1) = Σ_{j≤n} W(j): W(0) = 0 and W(n+1) = 0 since S(n, n+1) = 0.
  W′-shift : up n W′ ≡ up n W
  W′-shift = begin
    up n W′
      ≡⟨ sym (ZP.+-identityˡ _) ⟩
    W 0 ⊕ up n W′
      ≡⟨ sym (up-shift n W) ⟩
    up n W ⊕ W (suc n)
      ≡⟨ cong (up n W ⊕_) top ⟩
    up n W ⊕ 0ℤ
      ≡⟨ ZP.+-identityʳ _ ⟩
    up n W ∎
    where
    top : W (suc n) ≡ 0ℤ
    top = trans (cong (λ t → (+ suc n) ⊛ ((+ t) ⊛ s (suc n) k)) (S-vanish n (suc n) (ℕP.n<1+n n)))
      (ZP.*-zeroʳ (+ suc n))

inversion : ∀ n k → M n k ≡ [ n ≟ k ]
inversion zero zero = refl
inversion zero (suc k) = refl
inversion (suc n) zero = step n zero
inversion (suc n) (suc k) = trans (step n (suc k)) (inversion n k)

private
  _ : s 4 2 ≡ + 11
  _ = refl
  _ : M 4 2 ≡ 0ℤ
  _ = refl
