{-# OPTIONS --safe --without-K #-}
-- Powers in the q-Newton basis.
--
-- In a commutative ring with an element q, let
--   N_k(x) = ∏_{l<k} (x − qˡ)                                   (`newton`)
-- be the q-Newton basis at the nodes 1, q, q², …. Then
--   xᵈ = Σ_{k ≤ d} [d, k]_q · N_k(x)                             (`power`),
-- with the Gaussian binomials of `Combinatorics.QBinomial`. Proof:
-- x·N_k = N_{k+1} + qᵏ·N_k, and the coefficients then satisfy the q-Pascal
-- rule [d+1, k+1] = [d, k] + q^(k+1)·[d, k+1]. At q = 1 this is the
-- expansion of xᵈ in the shifted powers (x − 1)ᵏ. The basis vanishes at
-- earlier nodes: N_k(qʲ) = 0 for j < k (`vanish`).
-- Reference: G. Gasper, M. Rahman, Basic Hypergeometric Series, 2nd ed.,
-- Cambridge University Press, 2004, §1.3 (q-binomial expansions);
-- G. E. Andrews, The Theory of Partitions (1976), Chapter 3.
open import Algebra.Bundles using (CommutativeRing)
module Combinatorics.QNewton {c ℓ} (R : CommutativeRing c ℓ) (q : CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Combinatorics.QBinomial commutativeSemiring q using (binom; binom-vanish)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_)
import Data.Sum.Base
import Relation.Binary.PropositionalEquality

newton : ℕ → Carrier → Carrier
newton zero x = 1#
newton (suc k) x = newton k x * (x - q ^ k)

-- Σ_{k ≤ m} f k.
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

  -- x·N_k = N_{k+1} + qᵏ·N_k.
  shift : ∀ k x → x * newton k x ≈ newton (suc k) x + q ^ k * newton k x
  shift k x = solve 3 (λ x n p → x :* n := n :* (x :- p) :+ p :* n) refl x (newton k x) (q ^ k)

power : ∀ d x → x ^ d ≈ up d (λ k → binom d k * newton k x)
power zero x = sym (*-identityʳ 1#)
power (suc d) x = begin
  x * x ^ d
    ≈⟨ *-congˡ (power d x) ⟩
  x * up d (λ k → binom d k * newton k x)
    ≈⟨ trans (sym (up-*ˡ d x _)) (up-cong d (λ k → solve 3 (λ x b n → x :* (b :* n) := b :* (x :* n)) refl x (binom d k) (newton k x))) ⟩
  up d (λ k → binom d k * (x * newton k x))
    ≈⟨ up-cong d (λ k → trans (*-congˡ (shift k x)) (distribˡ (binom d k) _ _)) ⟩
  up d (λ k → binom d k * newton (suc k) x + binom d k * (q ^ k * newton k x))
    ≈⟨ up-+ d _ _ ⟩
  A + B
    ≈⟨ +-congˡ (trans (sym (+-identityʳ B)) (trans (+-congˡ (sym top)) (up-shift d (λ k → binom d k * (q ^ k * newton k x))))) ⟩
  A + (binom d 0 * (1# * newton 0 x) + up d (λ k → binom d (suc k) * (q ^ suc k * newton (suc k) x)))
    ≈⟨ solve 3 (λ a h c → a :+ (h :+ c) := h :+ (a :+ c)) refl A _ _ ⟩
  binom d 0 * (1# * newton 0 x) + (A + up d (λ k → binom d (suc k) * (q ^ suc k * newton (suc k) x)))
    ≈⟨ +-cong (trans (*-congʳ (zero-binom d)) (*-identityˡ _)) (trans (sym (up-+ d _ _)) (up-cong d pascal)) ⟩
  newton 0 x * 1# + up d (λ k → binom (suc d) (suc k) * newton (suc k) x)
    ≈⟨ +-congʳ (trans (*-identityʳ _) (sym (*-identityˡ _))) ⟩
  binom (suc d) 0 * newton 0 x + up d (λ k → binom (suc d) (suc k) * newton (suc k) x)
    ≈⟨ up-shift d (λ k → binom (suc d) k * newton k x) ⟨
  up (suc d) (λ k → binom (suc d) k * newton k x) ∎
  where
  A = up d (λ k → binom d k * newton (suc k) x)
  B = up d (λ k → binom d k * (q ^ k * newton k x))
  zero-binom : ∀ d → binom d 0 ≈ 1#
  zero-binom zero = refl
  zero-binom (suc d) = refl
  top : binom d (suc d) * (q ^ suc d * newton (suc d) x) ≈ 0#
  top = trans (*-congʳ (binom-vanish d (suc d) (s≤s ℕP.≤-refl))) (zeroˡ _)
  pascal : ∀ k → binom d k * newton (suc k) x + binom d (suc k) * (q ^ suc k * newton (suc k) x)
                 ≈ binom (suc d) (suc k) * newton (suc k) x
  pascal k = solve 4 (λ a b p n → a :* n :+ b :* (p :* n) := (a :+ p :* b) :* n) refl
    (binom d k) (binom d (suc k)) (q ^ suc k) (newton (suc k) x)

-- The basis is triangular at the nodes: N_k(qʲ) = 0 for j < k.
vanish : ∀ {j} k → j ℕ.< k → newton k (q ^ j) ≈ 0#
vanish {j} (suc k) j<1+k with ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred j<1+k)
... | Data.Sum.Base.inj₁ j<k = trans (*-congʳ (vanish k j<k)) (zeroˡ _)
... | Data.Sum.Base.inj₂ Relation.Binary.PropositionalEquality.refl = trans (*-congˡ (-‿inverseʳ (q ^ j))) (zeroʳ _)
