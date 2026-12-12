{-# OPTIONS --safe --without-K #-}
-- The signed Lah matrix inverts the Lah matrix:
--   Σ_{j ≤ n} λ(n, j)·L(j, k) = [n = k]                          (`inversion`),
-- with λ(n, j) = (−1)^{n+j}·L(n, j) (`signed-lah`). In basis terms, rising
-- factorials at −x are signed falling factorials, so the change of basis
-- from rising to falling factorials is its own inverse up to sign.
-- Proof: M(n, k) = Σ_j λ(n, j)·L(j, k) satisfies
-- M(n+1, k) = M(n, k−1) + (k − n)·M(n, k), solved by [n = k].
-- Reference: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., §1.9;
-- OEIS A008297.
module Combinatorics.LahInversion where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; 0ℤ; 1ℤ; _-_)
open import Data.Integer.Base using () renaming (_+_ to _⊕_; _*_ to _⊛_)
import Data.Integer.Properties as ZP
open import Ring.IntegerSolver ZP.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; _:-_; :-_)
open import Relation.Binary.PropositionalEquality
open import Combinatorics.Stirling ZP.+-*-commutativeRing using (lah; up)
open import Combinatorics.StirlingInversion using ([_≟_])
open ≡-Reasoning

-- λ(n+1, j+1) = λ(n, j) − (n + j + 1)·λ(n, j+1).
λ′ : ℕ → ℕ → ℤ
λ′ zero zero = 1ℤ
λ′ zero (suc k) = 0ℤ
λ′ (suc n) zero = 0ℤ
λ′ (suc n) (suc j) = λ′ n j - (+ (n ℕ.+ suc j)) ⊛ λ′ n (suc j)

sgn : ℕ → ℤ
sgn zero = 1ℤ
sgn (suc n) = - sgn n

signed-lah : ∀ n k → λ′ n k ≡ sgn (n ℕ.+ k) ⊛ (+ lah n k)
signed-lah zero zero = refl
signed-lah zero (suc k) = sym (ZP.*-zeroʳ (sgn (suc k)))
signed-lah (suc n) zero = sym (ZP.*-zeroʳ (sgn (suc n ℕ.+ 0)))
signed-lah (suc n) (suc k) = begin
  λ′ n k - (+ (n ℕ.+ suc k)) ⊛ λ′ n (suc k)
    ≡⟨ cong₂ (λ a b → a - (+ (n ℕ.+ suc k)) ⊛ b) (signed-lah n k) (signed-lah n (suc k)) ⟩
  s ⊛ (+ lah n k) - (+ (n ℕ.+ suc k)) ⊛ (sgn (n ℕ.+ suc k) ⊛ (+ lah n (suc k)))
    ≡⟨ cong (λ t → s ⊛ (+ lah n k) - (+ (n ℕ.+ suc k)) ⊛ (t ⊛ (+ lah n (suc k)))) (sgn-suc n k) ⟩
  s ⊛ (+ lah n k) - (+ (n ℕ.+ suc k)) ⊛ ((- s) ⊛ (+ lah n (suc k)))
    ≡⟨ solve 4 (λ s a c b → s :* a :- c :* ((:- s) :* b) := s :* (a :+ c :* b)) refl s (+ lah n k) (+ (n ℕ.+ suc k)) (+ lah n (suc k)) ⟩
  s ⊛ ((+ lah n k) ⊕ (+ (n ℕ.+ suc k)) ⊛ (+ lah n (suc k)))
    ≡⟨ cong (s ⊛_) (trans (cong ((+ lah n k) ⊕_) (sym (ZP.pos-* (n ℕ.+ suc k) (lah n (suc k))))) (sym (ZP.pos-+ (lah n k) _))) ⟩
  s ⊛ (+ lah (suc n) (suc k))
    ≡⟨ cong (_⊛ (+ lah (suc n) (suc k))) (sym (trans (cong -_ (sgn-suc n k)) (ZP.neg-involutive s))) ⟩
  sgn (suc n ℕ.+ suc k) ⊛ (+ lah (suc n) (suc k)) ∎
  where
  s = sgn (n ℕ.+ k)
  sgn-suc : ∀ n k → sgn (n ℕ.+ suc k) ≡ - sgn (n ℕ.+ k)
  sgn-suc n k = cong sgn (ℕP.+-suc n k)

M : ℕ → ℕ → ℤ
M n k = up n (λ j → λ′ n j ⊛ (+ lah j k))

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

  up-*ˡ : ∀ m a (f : ℕ → ℤ) → up m (λ j → a ⊛ f j) ≡ a ⊛ up m f
  up-*ˡ zero a f = refl
  up-*ˡ (suc m) a f = trans (cong (_⊕ a ⊛ f (suc m)) (up-*ˡ m a f)) (sym (ZP.*-distribˡ-+ a (up m f) _))

  up-shift : ∀ m (f : ℕ → ℤ) → up (suc m) f ≡ f 0 ⊕ up m (λ k → f (suc k))
  up-shift zero f = refl
  up-shift (suc m) f = trans (cong (_⊕ f (suc (suc m))) (up-shift m f)) (ZP.+-assoc (f 0) _ _)

  up-zero : ∀ m → up m (λ _ → 0ℤ) ≡ 0ℤ
  up-zero zero = refl
  up-zero (suc m) = cong (_⊕ 0ℤ) (up-zero m)

  λ-vanish : ∀ n k → n ℕ.< k → λ′ n k ≡ 0ℤ
  λ-vanish zero (suc k) _ = refl
  λ-vanish (suc n) (suc k) (ℕ.s≤s n<k) = trans (cong₂ (λ a b → a - (+ (n ℕ.+ suc k)) ⊛ b) (λ-vanish n k n<k) (λ-vanish n (suc k) (ℕP.m<n⇒m<1+n n<k)))
    (cong (λ t → 0ℤ - t) (ZP.*-zeroʳ (+ (n ℕ.+ suc k))))

  nλ0 : ∀ n → (+ n) ⊛ λ′ n 0 ≡ 0ℤ
  nλ0 zero = refl
  nλ0 (suc n) = ZP.*-zeroʳ (+ suc n)

  L↓ : ℕ → ℕ → ℕ
  L↓ j zero = 0
  L↓ j (suc k) = lah j k

  -- L(j+1, k) = L(j, k−1) + (j + k)·L(j, k).
  L-step : ∀ j k → + lah (suc j) k ≡ + L↓ j k ⊕ (+ (j ℕ.+ k)) ⊛ (+ lah j k)
  L-step zero zero = refl
  L-step (suc j) zero = sym (trans (ZP.+-identityˡ _) (ZP.*-zeroʳ (+ (suc j ℕ.+ 0))))
  L-step j (suc k) = trans (ZP.pos-+ (lah j k) _) (cong (+ lah j k ⊕_) (ZP.pos-* (j ℕ.+ suc k) (lah j (suc k))))

  M↓ : ℕ → ℕ → ℤ
  M↓ n zero = 0ℤ
  M↓ n (suc k) = M n k

  first : ∀ n k → up n (λ j → λ′ n j ⊛ (+ L↓ j k)) ≡ M↓ n k
  first n zero = trans (up-cong n (λ j → ZP.*-zeroʳ (λ′ n j))) (up-zero n)
  first n (suc k) = refl

step : ∀ n k → M (suc n) k ≡ M↓ n k ⊕ ((+ k) - (+ n)) ⊛ M n k
step n k = begin
  up (suc n) (λ j → λ′ (suc n) j ⊛ (+ lah j k))
    ≡⟨ up-shift n _ ⟩
  0ℤ ⊕ up n (λ j → (λ′ n j - (+ (n ℕ.+ suc j)) ⊛ λ′ n (suc j)) ⊛ (+ lah (suc j) k))
    ≡⟨ ZP.+-identityˡ _ ⟩
  up n (λ j → (λ′ n j - (+ (n ℕ.+ suc j)) ⊛ λ′ n (suc j)) ⊛ (+ lah (suc j) k))
    ≡⟨ up-cong n split ⟩
  up n (λ j → (λ′ n j ⊛ (+ L↓ j k) ⊕ (+ (j ℕ.+ k)) ⊛ T j) - V (suc j))
    ≡⟨ trans (up-- n _ _) (cong₂ _-_ (up-+ n _ _) refl) ⟩
  (up n (λ j → λ′ n j ⊛ (+ L↓ j k)) ⊕ up n (λ j → (+ (j ℕ.+ k)) ⊛ T j)) - up n (λ j → V (suc j))
    ≡⟨ cong₂ (λ a b → (a ⊕ up n (λ j → (+ (j ℕ.+ k)) ⊛ T j)) - b) (first n k) tail ⟩
  (M↓ n k ⊕ up n (λ j → (+ (j ℕ.+ k)) ⊛ T j)) - up n V
    ≡⟨ solve 3 (λ a b c → (a :+ b) :- c := a :+ (b :- c)) refl (M↓ n k) _ (up n V) ⟩
  M↓ n k ⊕ (up n (λ j → (+ (j ℕ.+ k)) ⊛ T j) - up n V)
    ≡⟨ cong (M↓ n k ⊕_) (trans (sym (up-- n _ _)) (trans (up-cong n diff) (up-*ˡ n ((+ k) - (+ n)) T))) ⟩
  M↓ n k ⊕ ((+ k) - (+ n)) ⊛ M n k ∎
  where
  T : ℕ → ℤ
  T j = λ′ n j ⊛ (+ lah j k)
  V : ℕ → ℤ
  V i = (+ (n ℕ.+ i)) ⊛ T i
  split : ∀ j → (λ′ n j - (+ (n ℕ.+ suc j)) ⊛ λ′ n (suc j)) ⊛ (+ lah (suc j) k)
              ≡ (λ′ n j ⊛ (+ L↓ j k) ⊕ (+ (j ℕ.+ k)) ⊛ T j) - V (suc j)
  split j = trans (solve 4 (λ a c b t → (a :- c :* b) :* t := a :* t :- c :* (b :* t)) refl (λ′ n j) (+ (n ℕ.+ suc j)) (λ′ n (suc j)) (+ lah (suc j) k))
    (cong (_- V (suc j)) (trans (cong (λ′ n j ⊛_) (L-step j k))
      (solve 4 (λ a d c b → a :* (d :+ c :* b) := a :* d :+ c :* (a :* b)) refl (λ′ n j) (+ L↓ j k) (+ (j ℕ.+ k)) (+ lah j k))))
  diff : ∀ j → (+ (j ℕ.+ k)) ⊛ T j - V j ≡ ((+ k) - (+ n)) ⊛ T j
  diff j = trans (cong₂ (λ a b → a ⊛ T j - b ⊛ T j) (ZP.pos-+ j k) (ZP.pos-+ n j))
    (solve 4 (λ j k n t → (j :+ k) :* t :- (n :+ j) :* t := (k :- n) :* t) refl (+ j) (+ k) (+ n) (T j))
  -- Σ_{j<n} V(j+1) = Σ_{j≤n} V(j): V(0) = n·λ(n, 0)·L(0, k) = 0, V(n+1) = 0.
  tail : up n (λ j → V (suc j)) ≡ up n V
  tail = sym (begin
    up n V                          ≡⟨ sym (ZP.+-identityʳ _) ⟩
    up n V ⊕ 0ℤ                     ≡⟨ cong (up n V ⊕_) (sym top) ⟩
    up n V ⊕ V (suc n)              ≡⟨ up-shift n V ⟩
    V 0 ⊕ up n (λ j → V (suc j))    ≡⟨ cong (_⊕ up n (λ j → V (suc j))) bottom ⟩
    0ℤ ⊕ up n (λ j → V (suc j))     ≡⟨ ZP.+-identityˡ _ ⟩
    up n (λ j → V (suc j)) ∎)
    where
    top : V (suc n) ≡ 0ℤ
    top = trans (cong (λ t → (+ (n ℕ.+ suc n)) ⊛ (t ⊛ (+ lah (suc n) k))) (λ-vanish n (suc n) (ℕP.n<1+n n))) (trans (cong ((+ (n ℕ.+ suc n)) ⊛_) (ZP.*-zeroˡ (+ lah (suc n) k))) (ZP.*-zeroʳ (+ (n ℕ.+ suc n))))
    bottom : V 0 ≡ 0ℤ
    bottom = trans (cong (_⊛ T 0) (cong +_ (ℕP.+-identityʳ n))) (trans (sym (ZP.*-assoc (+ n) (λ′ n 0) _)) (trans (cong (_⊛ (+ lah 0 k)) (nλ0 n)) refl))

private
  diag : ∀ n k → ((+ k) - (+ n)) ⊛ [ n ≟ k ] ≡ 0ℤ
  diag zero zero = refl
  diag zero (suc k) = ZP.*-zeroʳ ((+ suc k) - (+ 0))
  diag (suc n) zero = ZP.*-zeroʳ ((+ 0) - (+ suc n))
  diag (suc n) (suc k) = trans (cong (_⊛ [ n ≟ k ]) (solve 3 (λ o x y → (o :+ x) :- (o :+ y) := x :- y) refl 1ℤ (+ k) (+ n))) (diag n k)

inversion : ∀ n k → M n k ≡ [ n ≟ k ]
inversion zero zero = refl
inversion zero (suc k) = refl
inversion (suc n) k = trans (step n k) (trans (cong₂ _⊕_ (down k) (trans (cong (((+ k) - (+ n)) ⊛_) (inversion n k)) (diag n k))) (ZP.+-identityʳ _))
  where
  down : ∀ k → M↓ n k ≡ [ suc n ≟ k ]
  down zero = refl
  down (suc k) = inversion n k

private
  _ : M 4 2 ≡ 0ℤ
  _ = refl
  _ : λ′ 3 1 ≡ + 6
  _ = refl
