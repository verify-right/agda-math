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
-- with nodes 0, 1, 2, … instead of 1, q, q², ….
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
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_)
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
