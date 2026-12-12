{-# OPTIONS --safe --without-K #-}
-- Stirling numbers of the second kind and falling factorials.
--
-- S(n, k) counts partitions of an n-set into k blocks; the new element
-- either forms its own block or joins one of k blocks:
--   S(0, 0) = 1, S(0, k+1) = 0, S(n+1, 0) = 0,
--   S(n+1, k+1) = S(n, k) + (k+1)·S(n, k+1)                     (`S`),
-- taken as the definition (the bijection with partitions is not
-- formalized). In any commutative ring, with (x)_k = x(x − 1)⋯(x − k + 1),
--   xⁿ = Σ_{k ≤ n} S(n, k)·(x)_k                                 (`power`).
-- Proof: x·(x)_k = (x)_{k+1} + k·(x)_k, and the coefficients follow the
-- recurrence of S. This is the q = 1 case of `Combinatorics.QNewton.power`
-- with nodes 0, 1, 2, … instead of 1, q, q², …. Dually, the unsigned
-- Stirling numbers of the first kind c(n, k) (`c₁`) expand rising
-- factorials: x(x + 1)⋯(x + n − 1) = Σ_k c(n, k)·xᵏ (`rising-power`), and
-- at −x the falling factorials: (x)_n = Σ_k (−1)ⁿ⁺ᵏ c(n, k)·xᵏ (`falling-power`).
-- Lah numbers L(n, k) (`lah`) convert rising to falling factorials:
-- x(x + 1)⋯(x + n − 1) = Σ_k L(n, k)·(x)_k (`rising-falling`).
-- Reference: R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed.
-- (2012), §1.9; OEIS A008277.
open import Algebra.Bundles using (CommutativeRing)
module Combinatorics.Stirling {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring renaming (_×_ to _·_) using (×-homo-+; ×-congʳ)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_)
open import Relation.Binary.PropositionalEquality using (_≡_)

S : ℕ → ℕ → ℕ
S zero zero = 1
S zero (suc k) = 0
S (suc n) zero = 0
S (suc n) (suc k) = S n k ℕ.+ suc k ℕ.* S n (suc k)

-- (x)_k = x(x − 1)⋯(x − k + 1), with k as the ring element k·1.
falling : ℕ → Carrier → Carrier
falling zero x = 1#
falling (suc k) x = falling k x * (x - k · 1#)

up : ℕ → (ℕ → Carrier) → Carrier
up zero f = f 0
up (suc m) f = up m f + f (suc m)

private
  up-cong : ∀ m {f g : ℕ → Carrier} → (∀ k → f k ≈ g k) → up m f ≈ up m g
  up-cong zero e = e 0
  up-cong (suc m) e = +-cong (up-cong m e) (e (suc m))

  up-+ : ∀ m (f g : ℕ → Carrier) → up m (λ k → f k + g k) ≈ up m f + up m g
  up-+ zero f g = refl
  up-+ (suc m) f g = trans (+-congʳ (up-+ m f g)) (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl (up m f) (up m g) _ _)

  up-*ˡ : ∀ m a (f : ℕ → Carrier) → up m (λ k → a * f k) ≈ a * up m f
  up-*ˡ zero a f = refl
  up-*ˡ (suc m) a f = trans (+-congʳ (up-*ˡ m a f)) (sym (distribˡ a (up m f) _))

  up-shift : ∀ m (f : ℕ → Carrier) → up (suc m) f ≈ f 0 + up m (λ k → f (suc k))
  up-shift zero f = refl
  up-shift (suc m) f = trans (+-congʳ (up-shift m f)) (+-assoc (f 0) _ _)

  -- (m · 1)·z = m · z and (a + b) · 1 = a · 1 + b · 1.
  scale : ∀ m z → (m · 1#) * z ≈ m · z
  scale m z = trans (Algebra.Properties.Semiring.Mult.×-assoc-* semiring m 1# z) (×-congʳ m (*-identityˡ z))
    where import Algebra.Properties.Semiring.Mult

  shift : ∀ k x → x * falling k x ≈ falling (suc k) x + (k · 1#) * falling k x
  shift k x = solve 3 (λ x f c → x :* f := f :* (x :- c) :+ c :* f) refl x (falling k x) (k · 1#)

power : ∀ n x → x ^ n ≈ up n (λ k → S n k · falling k x)
power zero x = sym (+-identityʳ 1#)
power (suc n) x = begin
  x * x ^ n
    ≈⟨ *-congˡ (power n x) ⟩
  x * up n (λ k → S n k · falling k x)
    ≈⟨ trans (sym (up-*ˡ n x _)) (up-cong n (λ k → trans (*-congˡ (sym (scale (S n k) _)))
         (solve 3 (λ x s f → x :* (s :* f) := s :* (x :* f)) refl x (S n k · 1#) (falling k x)))) ⟩
  up n (λ k → (S n k · 1#) * (x * falling k x))
    ≈⟨ up-cong n (λ k → trans (*-congˡ (shift k x)) (distribˡ _ _ _)) ⟩
  up n (λ k → (S n k · 1#) * falling (suc k) x + (S n k · 1#) * ((k · 1#) * falling k x))
    ≈⟨ up-+ n _ _ ⟩
  A + B
    ≈⟨ +-congˡ (trans (sym (+-identityʳ B)) (trans (+-congˡ (sym top)) (up-shift n (λ k → (S n k · 1#) * ((k · 1#) * falling k x))))) ⟩
  A + ((S n 0 · 1#) * ((0 · 1#) * falling 0 x) + up n (λ k → (S n (suc k) · 1#) * ((suc k · 1#) * falling (suc k) x)))
    ≈⟨ +-congˡ (+-congʳ (trans (*-congˡ (zeroˡ _)) (zeroʳ _))) ⟩
  A + (0# + up n (λ k → (S n (suc k) · 1#) * ((suc k · 1#) * falling (suc k) x)))
    ≈⟨ trans (+-congˡ (+-identityˡ _)) (sym (up-+ n _ _)) ⟩
  up n (λ k → (S n k · 1#) * falling (suc k) x + (S n (suc k) · 1#) * ((suc k · 1#) * falling (suc k) x))
    ≈⟨ up-cong n pascal ⟩
  up n (λ k → S (suc n) (suc k) · falling (suc k) x)
    ≈⟨ sym (trans (up-shift n (λ k → S (suc n) k · falling k x)) (trans (+-congʳ (zero-left (falling 0 x))) (+-identityˡ _))) ⟩
  up (suc n) (λ k → S (suc n) k · falling k x) ∎
  where
  A = up n (λ k → (S n k · 1#) * falling (suc k) x)
  B = up n (λ k → (S n k · 1#) * ((k · 1#) * falling k x))
  zero-left : ∀ z → 0 · z ≈ 0#
  zero-left z = refl
  S-vanish : ∀ n k → n ℕ.< k → S n k ≡ 0
  S-vanish zero (suc k) _ = Relation.Binary.PropositionalEquality.refl
    where import Relation.Binary.PropositionalEquality
  S-vanish (suc n) (suc k) (s≤s n<k) = Relation.Binary.PropositionalEquality.cong₂ ℕ._+_ (S-vanish n k n<k)
    (Relation.Binary.PropositionalEquality.trans (Relation.Binary.PropositionalEquality.cong (suc k ℕ.*_) (S-vanish n (suc k) (ℕP.m<n⇒m<1+n n<k)))
      (ℕP.*-zeroʳ (suc k)))
    where import Relation.Binary.PropositionalEquality
  top : (S n (suc n) · 1#) * ((suc n · 1#) * falling (suc n) x) ≈ 0#
  top = trans (*-congʳ (reflexive (Relation.Binary.PropositionalEquality.cong (_· 1#) (S-vanish n (suc n) (ℕP.n<1+n n))))) (zeroˡ _)
    where import Relation.Binary.PropositionalEquality
  pascal : ∀ k → (S n k · 1#) * falling (suc k) x + (S n (suc k) · 1#) * ((suc k · 1#) * falling (suc k) x)
                 ≈ S (suc n) (suc k) · falling (suc k) x
  pascal k = begin
    (S n k · 1#) * f + (S n (suc k) · 1#) * ((suc k · 1#) * f)
      ≈⟨ solve 4 (λ a b c f → a :* f :+ b :* (c :* f) := (a :+ c :* b) :* f) refl (S n k · 1#) (S n (suc k) · 1#) (suc k · 1#) f ⟩
    ((S n k · 1#) + (suc k · 1#) * (S n (suc k) · 1#)) * f
      ≈⟨ *-congʳ (trans (+-congˡ (scale (suc k) _)) (trans (+-congˡ (sym (×-assoc′ (suc k) (S n (suc k))))) (sym (×-homo-+ 1# (S n k) _)))) ⟩
    (S (suc n) (suc k) · 1#) * f
      ≈⟨ scale (S (suc n) (suc k)) f ⟩
    S (suc n) (suc k) · f ∎
    where
    f = falling (suc k) x
    ×-assoc′ : ∀ m n → (m ℕ.* n) · 1# ≈ m · (n · 1#)
    ×-assoc′ m n = sym (Algebra.Properties.Semiring.Mult.×-assocˡ semiring 1# m n)
      where import Algebra.Properties.Semiring.Mult

private
  -- S(4, 2) = 7: the 2-block partitions of a 4-set.
  _ : S 4 2 ≡ 7
  _ = Relation.Binary.PropositionalEquality.refl
    where import Relation.Binary.PropositionalEquality

------------------------------------------------------------------------
-- First kind: rising factorials in the power basis.

-- Unsigned Stirling numbers of the first kind (permutations of n letters
-- with k cycles): c(n+1, k+1) = c(n, k) + n·c(n, k+1).
c₁ : ℕ → ℕ → ℕ
c₁ zero zero = 1
c₁ zero (suc k) = 0
c₁ (suc n) zero = 0
c₁ (suc n) (suc k) = c₁ n k ℕ.+ n ℕ.* c₁ n (suc k)

-- x^(n) = x(x + 1)⋯(x + n − 1).
rising : ℕ → Carrier → Carrier
rising zero x = 1#
rising (suc n) x = rising n x * (x + n · 1#)

private
  c₁-vanish : ∀ n k → n ℕ.< k → c₁ n k ≡ 0
  c₁-vanish zero (suc k) _ = Relation.Binary.PropositionalEquality.refl
    where import Relation.Binary.PropositionalEquality
  c₁-vanish (suc n) (suc k) (s≤s n<k) = Relation.Binary.PropositionalEquality.cong₂ ℕ._+_ (c₁-vanish n k n<k)
    (Relation.Binary.PropositionalEquality.trans (Relation.Binary.PropositionalEquality.cong (n ℕ.*_) (c₁-vanish n (suc k) (ℕP.m<n⇒m<1+n n<k))) (ℕP.*-zeroʳ n))
    where import Relation.Binary.PropositionalEquality

rising-power : ∀ n x → rising n x ≈ up n (λ k → c₁ n k · x ^ k)
rising-power zero x = sym (+-identityʳ 1#)
rising-power (suc n) x = begin
  rising n x * (x + N)
    ≈⟨ *-congʳ (rising-power n x) ⟩
  up n (λ k → c₁ n k · x ^ k) * (x + N)
    ≈⟨ trans (*-comm _ _) (trans (sym (up-*ˡ n (x + N) _)) (up-cong n (λ k → split k))) ⟩
  up n (λ k → (c₁ n k · 1#) * x ^ suc k + N * ((c₁ n k · 1#) * x ^ k))
    ≈⟨ up-+ n _ _ ⟩
  A + B
    ≈⟨ +-congˡ up-shift′ ⟩
  A + (N * ((c₁ n 0 · 1#) * x ^ 0) + up n (λ k → N * ((c₁ n (suc k) · 1#) * x ^ suc k)))
    ≈⟨ solve 3 (λ a h t → a :+ (h :+ t) := h :+ (a :+ t)) refl A _ _ ⟩
  N * ((c₁ n 0 · 1#) * x ^ 0) + (A + up n (λ k → N * ((c₁ n (suc k) · 1#) * x ^ suc k)))
    ≈⟨ +-cong head (trans (sym (up-+ n _ _)) (up-cong n coeff)) ⟩
  c₁ (suc n) 0 · x ^ 0 + up n (λ k → c₁ (suc n) (suc k) · x ^ suc k)
    ≈⟨ sym (up-shift n (λ k → c₁ (suc n) k · x ^ k)) ⟩
  up (suc n) (λ k → c₁ (suc n) k · x ^ k) ∎
  where
  N = n · 1#
  A = up n (λ k → (c₁ n k · 1#) * x ^ suc k)
  B = up n (λ k → N * ((c₁ n k · 1#) * x ^ k))
  split : ∀ k → (x + N) * (c₁ n k · x ^ k) ≈ (c₁ n k · 1#) * x ^ suc k + N * ((c₁ n k · 1#) * x ^ k)
  split k = trans (*-congˡ (sym (scale (c₁ n k) (x ^ k))))
    (solve 4 (λ x n c p → (x :+ n) :* (c :* p) := c :* (x :* p) :+ n :* (c :* p)) refl x N (c₁ n k · 1#) (x ^ k))
  -- B over 0..n equals its shift: the top term vanishes.
  up-shift′ : B ≈ N * ((c₁ n 0 · 1#) * x ^ 0) + up n (λ k → N * ((c₁ n (suc k) · 1#) * x ^ suc k))
  up-shift′ = trans (sym (+-identityʳ B)) (trans (+-congˡ (sym top)) (up-shift n (λ k → N * ((c₁ n k · 1#) * x ^ k))))
    where
    top : N * ((c₁ n (suc n) · 1#) * x ^ suc n) ≈ 0#
    top = trans (*-congˡ (trans (*-congʳ (reflexive (Relation.Binary.PropositionalEquality.cong (_· 1#) (c₁-vanish n (suc n) (ℕP.n<1+n n))))) (zeroˡ _))) (zeroʳ N)
      where import Relation.Binary.PropositionalEquality
  head : N * ((c₁ n 0 · 1#) * x ^ 0) ≈ c₁ (suc n) 0 · x ^ 0
  head = zero-term n
    where
    zero-term : ∀ m → (m · 1#) * ((c₁ m 0 · 1#) * x ^ 0) ≈ 0#
    zero-term zero = zeroˡ _
    zero-term (suc m) = trans (*-congˡ (zeroˡ _)) (zeroʳ _)
  coeff : ∀ k → (c₁ n k · 1#) * x ^ suc k + N * ((c₁ n (suc k) · 1#) * x ^ suc k) ≈ c₁ (suc n) (suc k) · x ^ suc k
  coeff k = begin
    (c₁ n k · 1#) * p + N * ((c₁ n (suc k) · 1#) * p)
      ≈⟨ solve 4 (λ a n b p → a :* p :+ n :* (b :* p) := (a :+ n :* b) :* p) refl (c₁ n k · 1#) N (c₁ n (suc k) · 1#) p ⟩
    ((c₁ n k · 1#) + N * (c₁ n (suc k) · 1#)) * p
      ≈⟨ *-congʳ (trans (+-congˡ (scale n _)) (trans (+-congˡ (Algebra.Properties.Semiring.Mult.×-assocˡ semiring 1# n (c₁ n (suc k))))
           (sym (×-homo-+ 1# (c₁ n k) (n ℕ.* c₁ n (suc k)))))) ⟩
    (c₁ (suc n) (suc k) · 1#) * p
      ≈⟨ scale (c₁ (suc n) (suc k)) p ⟩
    c₁ (suc n) (suc k) · p ∎
    where
    p = x ^ suc k
    import Algebra.Properties.Semiring.Mult

-- (−x)^(n) = (−1)ⁿ·(x)_n: rising factorials at −x are signed falling ones.
-- (−1)ⁿ.
sgn : ℕ → Carrier
sgn zero = 1#
sgn (suc n) = - sgn n

rising-neg : ∀ n x → rising n (- x) ≈ sgn n * falling n x
rising-neg zero x = sym (*-identityˡ 1#)
rising-neg (suc n) x = begin
  rising n (- x) * (- x + n · 1#)
    ≈⟨ *-congʳ (rising-neg n x) ⟩
  sgn n * falling n x * (- x + n · 1#)
    ≈⟨ solve 4 (λ s f x c → s :* f :* (:- x :+ c) := (:- s) :* (f :* (x :- c))) refl (sgn n) (falling n x) x (n · 1#) ⟩
  - sgn n * (falling n x * (x - n · 1#)) ∎

private
  sgn² : ∀ n → sgn n * sgn n ≈ 1#
  sgn² zero = *-identityˡ 1#
  sgn² (suc n) = trans (solve 1 (λ s → (:- s) :* (:- s) := s :* s) refl (sgn n)) (sgn² n)

  neg-pow : ∀ k x → (- x) ^ k ≈ sgn k * x ^ k
  neg-pow zero x = sym (*-identityˡ 1#)
  neg-pow (suc k) x = trans (*-congˡ (neg-pow k x))
    (solve 3 (λ x s p → (:- x) :* (s :* p) := (:- s) :* (x :* p)) refl x (sgn k) (x ^ k))

-- (x)_n = Σ_k (−1)ⁿ⁺ᵏ·c(n, k)·xᵏ: falling factorials in the power basis.
falling-power : ∀ n x → falling n x ≈ up n (λ k → (sgn n * sgn k) * (c₁ n k · x ^ k))
falling-power n x = begin
  falling n x
    ≈⟨ sym (trans (sym (*-assoc (sgn n) (sgn n) _)) (trans (*-congʳ (sgn² n)) (*-identityˡ _))) ⟩
  sgn n * (sgn n * falling n x)
    ≈⟨ *-congˡ (sym (rising-neg n x)) ⟩
  sgn n * rising n (- x)
    ≈⟨ *-congˡ (rising-power n (- x)) ⟩
  sgn n * up n (λ k → c₁ n k · (- x) ^ k)
    ≈⟨ trans (sym (up-*ˡ n (sgn n) _)) (up-cong n (λ k → term k)) ⟩
  up n (λ k → (sgn n * sgn k) * (c₁ n k · x ^ k)) ∎
  where
  term : ∀ k → sgn n * (c₁ n k · (- x) ^ k) ≈ (sgn n * sgn k) * (c₁ n k · x ^ k)
  term k = begin
    sgn n * (c₁ n k · (- x) ^ k)
      ≈⟨ *-congˡ (trans (sym (scale (c₁ n k) _)) (*-congˡ (neg-pow k x))) ⟩
    sgn n * ((c₁ n k · 1#) * (sgn k * x ^ k))
      ≈⟨ solve 4 (λ a c b p → a :* (c :* (b :* p)) := (a :* b) :* (c :* p)) refl (sgn n) (c₁ n k · 1#) (sgn k) (x ^ k) ⟩
    (sgn n * sgn k) * ((c₁ n k · 1#) * x ^ k)
      ≈⟨ *-congˡ (scale (c₁ n k) _) ⟩
    (sgn n * sgn k) * (c₁ n k · x ^ k) ∎

------------------------------------------------------------------------
-- Lah numbers: rising factorials in the falling-factorial basis.

-- Unsigned Lah numbers (partitions of an n-set into k nonempty linearly
-- ordered blocks): L(n+1, k+1) = L(n, k) + (n + k + 1)·L(n, k+1).
-- Reference: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., §1.9
-- (Exercise on Lah numbers); OEIS A271703.
lah : ℕ → ℕ → ℕ
lah zero zero = 1
lah zero (suc k) = 0
lah (suc n) zero = 0
lah (suc n) (suc k) = lah n k ℕ.+ (n ℕ.+ suc k) ℕ.* lah n (suc k)

private
  lah-vanish : ∀ n k → n ℕ.< k → lah n k ≡ 0
  lah-vanish zero (suc k) _ = Relation.Binary.PropositionalEquality.refl
    where import Relation.Binary.PropositionalEquality
  lah-vanish (suc n) (suc k) (s≤s n<k) = Relation.Binary.PropositionalEquality.cong₂ ℕ._+_ (lah-vanish n k n<k)
    (Relation.Binary.PropositionalEquality.trans (Relation.Binary.PropositionalEquality.cong ((n ℕ.+ suc k) ℕ.*_) (lah-vanish n (suc k) (ℕP.m<n⇒m<1+n n<k))) (ℕP.*-zeroʳ (n ℕ.+ suc k)))
    where import Relation.Binary.PropositionalEquality

  -- (x)_k·(x + n) = (x)_{k+1} + (n + k)·(x)_k.
  lah-shift : ∀ n k x → (x + n · 1#) * falling k x ≈ falling (suc k) x + ((n ℕ.+ k) · 1#) * falling k x
  lah-shift n k x = begin
    (x + N) * f
      ≈⟨ solve 4 (λ x n c f → (x :+ n) :* f := f :* (x :- c) :+ (n :+ c) :* f) refl x N (k · 1#) f ⟩
    f * (x - k · 1#) + (N + k · 1#) * f
      ≈⟨ +-congˡ (*-congʳ (sym (×-homo-+ 1# n k))) ⟩
    falling (suc k) x + ((n ℕ.+ k) · 1#) * f ∎
    where
    N = n · 1#
    f = falling k x

-- x^(n) = Σ_k L(n, k)·(x)_k.
rising-falling : ∀ n x → rising n x ≈ up n (λ k → lah n k · falling k x)
rising-falling zero x = sym (+-identityʳ 1#)
rising-falling (suc n) x = begin
  rising n x * (x + N)
    ≈⟨ *-congʳ (rising-falling n x) ⟩
  up n (λ k → lah n k · falling k x) * (x + N)
    ≈⟨ trans (*-comm _ _) (trans (sym (up-*ˡ n (x + N) _)) (up-cong n split)) ⟩
  up n (λ k → (lah n k · 1#) * falling (suc k) x + ((n ℕ.+ k) · 1#) * ((lah n k · 1#) * falling k x))
    ≈⟨ up-+ n _ _ ⟩
  A + B
    ≈⟨ +-congˡ B-shift ⟩
  A + (T 0 + up n (λ k → T (suc k)))
    ≈⟨ solve 3 (λ a h t → a :+ (h :+ t) := h :+ (a :+ t)) refl A _ _ ⟩
  T 0 + (A + up n (λ k → T (suc k)))
    ≈⟨ +-cong head (trans (sym (up-+ n _ _)) (up-cong n coeff)) ⟩
  lah (suc n) 0 · falling 0 x + up n (λ k → lah (suc n) (suc k) · falling (suc k) x)
    ≈⟨ sym (up-shift n (λ k → lah (suc n) k · falling k x)) ⟩
  up (suc n) (λ k → lah (suc n) k · falling k x) ∎
  where
  N = n · 1#
  T : ℕ → Carrier
  T k = ((n ℕ.+ k) · 1#) * ((lah n k · 1#) * falling k x)
  A = up n (λ k → (lah n k · 1#) * falling (suc k) x)
  B = up n T
  split : ∀ k → (x + N) * (lah n k · falling k x)
              ≈ (lah n k · 1#) * falling (suc k) x + ((n ℕ.+ k) · 1#) * ((lah n k · 1#) * falling k x)
  split k = begin
    (x + N) * (lah n k · falling k x)
      ≈⟨ *-congˡ (sym (scale (lah n k) _)) ⟩
    (x + N) * ((lah n k · 1#) * falling k x)
      ≈⟨ solve 3 (λ y l f → y :* (l :* f) := l :* (y :* f)) refl (x + N) (lah n k · 1#) (falling k x) ⟩
    (lah n k · 1#) * ((x + N) * falling k x)
      ≈⟨ *-congˡ (lah-shift n k x) ⟩
    (lah n k · 1#) * (falling (suc k) x + ((n ℕ.+ k) · 1#) * falling k x)
      ≈⟨ solve 4 (λ l g c f → l :* (g :+ c :* f) := l :* g :+ c :* (l :* f)) refl (lah n k · 1#) (falling (suc k) x) ((n ℕ.+ k) · 1#) (falling k x) ⟩
    (lah n k · 1#) * falling (suc k) x + ((n ℕ.+ k) · 1#) * ((lah n k · 1#) * falling k x) ∎
  B-shift : B ≈ T 0 + up n (λ k → T (suc k))
  B-shift = trans (sym (+-identityʳ B)) (trans (+-congˡ (sym top)) (up-shift n T))
    where
    top : T (suc n) ≈ 0#
    top = trans (*-congˡ (trans (*-congʳ (reflexive (Relation.Binary.PropositionalEquality.cong (_· 1#) (lah-vanish n (suc n) (ℕP.n<1+n n))))) (zeroˡ _))) (zeroʳ _)
      where import Relation.Binary.PropositionalEquality
  -- T 0 = n·L(n, 0)·1 = 0: n = 0 or L(n, 0) = 0.
  head : T 0 ≈ lah (suc n) 0 · falling 0 x
  head = zero-term n
    where
    zero-term : ∀ m → ((m ℕ.+ 0) · 1#) * ((lah m 0 · 1#) * falling 0 x) ≈ 0#
    zero-term zero = zeroˡ _
    zero-term (suc m) = trans (*-congˡ (zeroˡ _)) (zeroʳ _)
  coeff : ∀ k → (lah n k · 1#) * falling (suc k) x + T (suc k) ≈ lah (suc n) (suc k) · falling (suc k) x
  coeff k = begin
    (lah n k · 1#) * f + ((n ℕ.+ suc k) · 1#) * ((lah n (suc k) · 1#) * f)
      ≈⟨ solve 4 (λ a c b f → a :* f :+ c :* (b :* f) := (a :+ c :* b) :* f) refl (lah n k · 1#) ((n ℕ.+ suc k) · 1#) (lah n (suc k) · 1#) f ⟩
    ((lah n k · 1#) + ((n ℕ.+ suc k) · 1#) * (lah n (suc k) · 1#)) * f
      ≈⟨ *-congʳ (trans (+-congˡ (scale (n ℕ.+ suc k) _)) (trans (+-congˡ (Algebra.Properties.Semiring.Mult.×-assocˡ semiring 1# (n ℕ.+ suc k) (lah n (suc k))))
           (sym (×-homo-+ 1# (lah n k) ((n ℕ.+ suc k) ℕ.* lah n (suc k)))))) ⟩
    (lah (suc n) (suc k) · 1#) * f
      ≈⟨ scale (lah (suc n) (suc k)) f ⟩
    lah (suc n) (suc k) · f ∎
    where
    f = falling (suc k) x
    import Algebra.Properties.Semiring.Mult

private
  -- L(3, 1) = 6, L(3, 2) = 6, L(3, 3) = 1: x(x+1)(x+2) = 6x + 6x(x−1) + x(x−1)(x−2).
  _ : lah 3 1 ≡ 6
  _ = Relation.Binary.PropositionalEquality.refl
    where import Relation.Binary.PropositionalEquality
  _ : lah 3 2 ≡ 6
  _ = Relation.Binary.PropositionalEquality.refl
    where import Relation.Binary.PropositionalEquality
