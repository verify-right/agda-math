------------------------------------------------------------------------
-- Sums of nilpotent elements are nilpotent
--
-- In a commutative ring, if xʲ = 0 and yᵏ = 0 then (x + y)^(j + k) = 0
-- (`sum-nilpotent`).  By the binomial theorem (standard library,
-- Algebra.Properties.CommutativeSemiring.Binomial) every term of the
-- expansion is a multiple of xⁱ y^(j+k−i), and either i ≥ j or
-- j + k − i ≥ k.  Together with Ring.Nilpotent.nilpotent-* this shows
-- that the nilpotent elements form an ideal (the nilradical).
--
-- Reference: M. F. Atiyah and I. G. Macdonald, "Introduction to
-- Commutative Algebra", Proposition 1.7; The Stacks Project, Tag 00EV
-- (https://stacks.math.columbia.edu/tag/00EV) and Lemma 10.32.3.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Ring.NilpotentSum {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-congˡ; ^-homo-*)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-congʳ)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-cong-≋)
open import Algebra.Properties.CommutativeSemiring.Binomial commutativeSemiring
  using (theorem; binomialExpansion; binomialTerm; binomial)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.Nilpotent R using (Nilpotent)

private
  times-zero : ∀ c → c × 0# ≈ 0#
  times-zero zero    = refl
  times-zero (suc c) = trans (+-identityˡ _) (times-zero c)

  scaled-zero : ∀ c {u} → u ≈ 0# → c × u ≈ 0#
  scaled-zero c eq = trans (×-congʳ c eq) (times-zero c)

  sum-zero : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zero zero    = refl
  sum-zero (suc n) = trans (+-identityˡ _) (sum-zero n)

  -- xⁱ = 0 whenever i ≥ j and xʲ = 0.
  above : ∀ {x j} i → x ^ j ≈ 0# → j ≤ i → x ^ i ≈ 0#
  above {x} {j} i xj j≤i = begin
    x ^ i                  ≡⟨ Relation.Binary.PropositionalEquality.cong (x ^_) (Relation.Binary.PropositionalEquality.sym (ℕP.m+[n∸m]≡n j≤i)) ⟩
    x ^ (j ℕ.+ (i ∸ j))    ≈⟨ ^-homo-* x j (i ∸ j) ⟩
    x ^ j * x ^ (i ∸ j)    ≈⟨ *-cong xj refl ⟩
    0# * x ^ (i ∸ j)       ≈⟨ zeroˡ _ ⟩
    0#                     ∎
    where import Relation.Binary.PropositionalEquality

sum-nilpotent : ∀ {x y j k} → x ^ j ≈ 0# → y ^ k ≈ 0# → (x + y) ^ (j ℕ.+ k) ≈ 0#
sum-nilpotent {x} {y} {j} {k} xj yk = begin
  (x + y) ^ (j ℕ.+ k)                     ≈⟨ theorem (j ℕ.+ k) x y ⟩
  binomialExpansion x y (j ℕ.+ k)         ≈⟨ sum-cong-≋ term-zero ⟩
  sum {suc (j ℕ.+ k)} (λ _ → 0#)          ≈⟨ sum-zero (suc (j ℕ.+ k)) ⟩
  0#                                       ∎
  where
  n = j ℕ.+ k
  term-zero : ∀ (i : Fin (suc n)) → binomialTerm x y n i ≈ 0#
  term-zero i with j ℕP.≤? toℕ i
  ... | yes j≤i =
    scaled-zero (n C toℕ i) {x ^ toℕ i * y ^ (n ∸ toℕ i)} (trans (*-cong (above (toℕ i) xj j≤i) refl) (zeroˡ _))
  ... | no i<j =
    scaled-zero (n C toℕ i) {x ^ toℕ i * y ^ (n ∸ toℕ i)} (trans (*-cong refl (above (n ∸ toℕ i) yk k≤)) (zeroʳ _))
    where
    k≤ : k ≤ n ∸ toℕ i
    i≤j : toℕ i ≤ j
    i≤j = ℕP.<⇒≤ (ℕP.≰⇒> i<j)
    k≤ = Relation.Binary.PropositionalEquality.subst (k ≤_)
           (Relation.Binary.PropositionalEquality.sym (ℕP.+-∸-comm k i≤j))
           (ℕP.m≤n+m k (j ∸ toℕ i))
      where import Relation.Binary.PropositionalEquality
