{-# OPTIONS --safe --without-K #-}
-- The flag identity for Gaussian binomials: in any commutative semiring,
--
--   [j+a+b, j+a]·[j+a, j] = [j+a+b, j]·[a+b, a]          (`flag`),
--
-- i.e. [m, k]·[k, j] = [m, j]·[m−j, k−j] for j ≤ k ≤ m. Over F_q both sides
-- count flags V_j ⊂ V_k ⊂ F_q^m of the given dimensions.
-- Proof by lexicographic induction on (j, a, b), expanding with the q-Pascal
-- rule [n+1, k+1] = [n, k] + q^(k+1)[n, k+1]. For j > 0 both sides split as
-- (term at j − 1) + q^j·(rest); `rest` proves the remaining terms agree, by
-- induction on a and b.
-- Reference: G. E. Andrews, The Theory of Partitions, Addison–Wesley
--   1976, Chapter 3 (q-multinomial coefficients); R. P. Stanley,
--   Enumerative Combinatorics, Vol. 1, 2nd ed., CUP 2012, Section 1.7.
open import Algebra.Bundles using (CommutativeSemiring)
module Combinatorics.QBinomialFlag {c ℓ} (R : CommutativeSemiring c ℓ) (q : CommutativeSemiring.Carrier R) where

open CommutativeSemiring R hiding (zero) renaming (_+_ to _⊕_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*)
open import Combinatorics.QBinomial R q using (binom; binom-zero; binom-vanish)
open import Combinatorics.QBinomialSymmetry R q using (diagonal)
open import Ring.NaturalSolver R using (solve; _:=_; _:+_; _:*_; con)

private
  ≡B : ∀ {m m′ k k′} → m ≡ m′ → k ≡ k′ → binom m k ≈ binom m′ k′
  ≡B e f = reflexive (P.cong₂ binom e f)

  below : ∀ {m k} → m ℕ.< k → binom m k ≈ 0#
  below {m} {k} = binom-vanish m k

  -- j + 0 < suc j and similar facts.
  lt0 : ∀ j → j + 0 ℕ.< suc j
  lt0 j = P.subst (ℕ._< suc j) (P.sym (ℕP.+-identityʳ j)) (ℕP.n<1+n j)

flag : ∀ j a b → binom (j + a + b) (j + a) * binom (j + a) j ≈ binom (j + a + b) j * binom (a + b) a
rest : ∀ j a b →
  binom (j + a + b) (j + a) * binom (j + a) (suc j) ⊕ q ^ a * (binom (j + a + b) (suc (j + a)) * binom (suc (j + a)) (suc j))
    ≈ binom (j + a + b) (suc j) * binom (a + b) a

flag zero a b = trans (*-congˡ (binom-zero a)) (trans (*-identityʳ _) (sym (trans (*-congʳ (binom-zero (a + b))) (*-identityˡ _))))
flag (suc j) a b = begin
  (P₀ ⊕ q ^ suc (j + a) * Q₀) * (U ⊕ q ^ suc j * V)
    ≈⟨ *-congʳ (+-congˡ (*-congʳ (^-homo-* q (suc j) a))) ⟩
  (P₀ ⊕ q ^ suc j * q ^ a * Q₀) * (U ⊕ q ^ suc j * V)
    ≈⟨ solve 6 (λ P Q U V s t → (P :+ s :* t :* Q) :* (U :+ s :* V) := P :* U :+ s :* (P :* V :+ t :* (Q :* (U :+ s :* V)))) refl P₀ Q₀ U V (q ^ suc j) (q ^ a) ⟩
  P₀ * U ⊕ q ^ suc j * (P₀ * V ⊕ q ^ a * (Q₀ * (U ⊕ q ^ suc j * V)))
    ≈⟨ +-cong (flag j a b) (*-congˡ (rest j a b)) ⟩
  binom N j * binom (a + b) a ⊕ q ^ suc j * (binom N (suc j) * binom (a + b) a)
    ≈⟨ solve 4 (λ x y s z → x :* z :+ s :* (y :* z) := (x :+ s :* y) :* z) refl (binom N j) (binom N (suc j)) (q ^ suc j) (binom (a + b) a) ⟩
  (binom N j ⊕ q ^ suc j * binom N (suc j)) * binom (a + b) a ∎
  where
  N = j + a + b
  P₀ = binom N (j + a)
  Q₀ = binom N (suc (j + a))
  U = binom (j + a) j
  V = binom (j + a) (suc j)

rest j zero b = begin
  binom N (j + 0) * binom (j + 0) (suc j) ⊕ 1# * (binom N (suc (j + 0)) * binom (suc (j + 0)) (suc j))
    ≈⟨ +-cong (trans (*-congˡ (below (lt0 j))) (zeroʳ _))
              (trans (*-identityˡ _) (*-cong (≡B {N} {N} {suc (j + 0)} {suc j} P.refl (P.cong suc (ℕP.+-identityʳ j))) (trans (≡B {suc (j + 0)} {suc j} {suc j} {suc j} (P.cong suc (ℕP.+-identityʳ j)) P.refl) (diagonal (suc j))))) ⟩
  0# ⊕ binom N (suc j) * 1#
    ≈⟨ solve 1 (λ x → con 0 :+ x :* con 1 := x :* con 1) refl (binom N (suc j)) ⟩
  binom N (suc j) * 1#
    ≈⟨ *-congˡ (binom-zero b) ⟨
  binom N (suc j) * binom b 0 ∎
  where N = j + 0 + b
rest j (suc a) zero = begin
  P₀ * V ⊕ q ^ suc a * (binom N (suc (j + suc a)) * W)
    ≈⟨ +-cong (trans (*-cong (≡B e₁ e₂) (≡B e₂ P.refl)) (flag (suc j) a 0))
              (trans (*-congˡ (trans (*-congʳ (below (P.subst (ℕ._< suc (j + suc a)) (P.sym (ℕP.+-identityʳ _)) (ℕP.n<1+n _)))) (zeroˡ _))) (zeroʳ _)) ⟩
  binom (suc j + a + 0) (suc j) * binom (a + 0) a ⊕ 0#
    ≈⟨ +-cong (*-cong (≡B (P.sym e₁) P.refl) (sym (trans (+-congˡ (trans (*-congˡ (below (lt0 a))) (zeroʳ _))) (+-identityʳ _)))) refl ⟩
  binom N (suc j) * (binom (a + 0) a ⊕ q ^ suc a * binom (a + 0) (suc a)) ⊕ 0#
    ≈⟨ +-identityʳ _ ⟩
  binom N (suc j) * binom (suc a + 0) (suc a) ∎
  where
  N = j + suc a + 0
  P₀ = binom N (j + suc a)
  V = binom (j + suc a) (suc j)
  W = binom (suc (j + suc a)) (suc j)
  e₂ : j + suc a ≡ suc (j + a)
  e₂ = ℕP.+-suc j a
  e₁ : N ≡ suc j + a + 0
  e₁ = P.cong (_+ 0) e₂
rest j (suc a) (suc b) = begin
  P₀ * V ⊕ q ^ suc a * (Q₀ * W)
    ≈⟨ +-cong (trans (*-cong (≡B e₁ e₂) (≡B e₂ P.refl)) (flag (suc j) a (suc b)))
              (*-congˡ (trans (*-cong (≡B e₃ P.refl) refl) (flag (suc j) (suc a) b))) ⟩
  binom (suc j + a + suc b) (suc j) * binom (a + suc b) a ⊕ q ^ suc a * (binom (suc j + suc a + b) (suc j) * binom (suc a + b) (suc a))
    ≈⟨ +-cong (*-congʳ (≡B (P.sym e₁) P.refl)) (*-congˡ (*-cong (≡B (P.sym e₃) P.refl) (≡B (P.sym (ℕP.+-suc a b)) P.refl))) ⟩
  binom N (suc j) * binom (a + suc b) a ⊕ q ^ suc a * (binom N (suc j) * binom (a + suc b) (suc a))
    ≈⟨ solve 4 (λ x y s z → x :* y :+ s :* (x :* z) := x :* (y :+ s :* z)) refl (binom N (suc j)) (binom (a + suc b) a) (q ^ suc a) (binom (a + suc b) (suc a)) ⟩
  binom N (suc j) * binom (suc a + suc b) (suc a) ∎
  where
  N = j + suc a + suc b
  P₀ = binom N (j + suc a)
  Q₀ = binom N (suc (j + suc a))
  V = binom (j + suc a) (suc j)
  W = binom (suc (j + suc a)) (suc j)
  e₂ : j + suc a ≡ suc (j + a)
  e₂ = ℕP.+-suc j a
  e₁ : N ≡ suc j + a + suc b
  e₁ = P.cong (_+ suc b) e₂
  e₃ : N ≡ suc j + suc a + b
  e₃ = ℕP.+-suc (j + suc a) b
