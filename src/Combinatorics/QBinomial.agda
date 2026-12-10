{-# OPTIONS --safe --without-K #-}
-- Gaussian binomial coefficients and the q-binomial theorem.
--
-- In a commutative semiring with an element q, define the Gaussian
-- binomials by the q-Pascal rule
--   [d+1, j+1] = [d, j] + q^(j+1)·[d, j+1],  [d, 0] = 1,  [0, j+1] = 0,
-- and the q-Pochhammer product (X; q)_d = ∏_{l<d} (1 + qˡX). Then
--   ∏_{l<d} (1 + qˡX) = Σ_{j≤d} q^(j(j−1)/2)·[d, j]·Xʲ   (`q-binomial`).
-- The proof is by induction on d, using
-- ∏_{l<d+1}(1 + qˡX) = (1 + X)·∏_{l<d}(1 + qˡ·qX) (`pochhammer-product`)
-- and the q-Pascal rule coefficientwise. In a ring, X ↦ −X gives the
-- form ∏(1 − qˡX) = Σ (−X)ʲ q^(j(j−1)/2) [d, j] used in the source. For q a
-- prime power, [d, j] counts the j-dimensional subspaces of F_q^d; that
-- counting interpretation is not proved here.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Combinatorics.lean, `New.q_binomial_submodule`
--   (related result: the same identity as a polynomial identity over
--   any commutative semiring, with Gaussian binomials in place of the
--   sum over subspaces). Reference: G. E. Andrews, The Theory of
--   Partitions, Cambridge University Press, 1976, Theorem 3.3.
open import Algebra.Bundles using (CommutativeSemiring)
module Combinatorics.QBinomial {c ℓ} (R : CommutativeSemiring c ℓ) (q : CommutativeSemiring.Carrier R) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*)
open import Algebra.Properties.CommutativeSemiring.Exp R using (^-distrib-*)
open import Ring.NaturalSolver R using (solve; _:=_; _:+_; _:*_; con)

-- Gaussian binomial [d, j] at q.
binom : ℕ → ℕ → Carrier
binom zero zero = 1#
binom zero (suc j) = 0#
binom (suc d) zero = 1#
binom (suc d) (suc j) = binom d j + q ^ suc j * binom d (suc j)

-- j(j−1)/2.
tri : ℕ → ℕ
tri zero = 0
tri (suc j) = j ℕ.+ tri j

-- Σ_{j<n} f j and ∏_{j<n} f j.
sum product : ℕ → (ℕ → Carrier) → Carrier
sum zero f = 0#
sum (suc n) f = f 0 + sum n (λ j → f (suc j))
product zero f = 1#
product (suc n) f = f 0 * product n (λ j → f (suc j))

-- (1 + X)(1 + qX)⋯(1 + q^(d−1)X), by recursion on d.
pochhammer : ℕ → Carrier → Carrier
pochhammer zero X = 1#
pochhammer (suc d) X = (1# + X) * pochhammer d (q * X)

term : ℕ → Carrier → ℕ → Carrier
term d X j = q ^ tri j * binom d j * X ^ j

-- Σ_{j≤d} q^(j(j−1)/2) [d, j] Xʲ.
expansion : ℕ → Carrier → Carrier
expansion d X = sum (suc d) (term d X)

private
  sum-cong : ∀ n {f g} → (∀ j → f j ≈ g j) → sum n f ≈ sum n g
  sum-cong zero h = refl
  sum-cong (suc n) h = +-cong (h 0) (sum-cong n (λ j → h (suc j)))

  sum-+ : ∀ n f g → sum n (λ j → f j + g j) ≈ sum n f + sum n g
  sum-+ zero f g = sym (+-identityˡ 0#)
  sum-+ (suc n) f g = trans (+-congˡ (sum-+ n _ _)) (solve 4 (λ a b c d → ((a :+ b) :+ (c :+ d)) := ((a :+ c) :+ (b :+ d))) refl _ _ _ _)

  sum-scale : ∀ n x f → sum n (λ j → x * f j) ≈ x * sum n f
  sum-scale zero x f = sym (zeroʳ x)
  sum-scale (suc n) x f = trans (+-congˡ (sum-scale n x _)) (sym (distribˡ x _ _))

  sum-last : ∀ n f → sum (suc n) f ≈ sum n f + f n
  sum-last zero f = trans (+-identityʳ _) (sym (+-identityˡ _))
  sum-last (suc n) f = trans (+-congˡ (sum-last n _)) (sym (+-assoc _ _ _))

  product-cong : ∀ n {f g} → (∀ j → f j ≈ g j) → product n f ≈ product n g
  product-cong zero h = refl
  product-cong (suc n) h = *-cong (h 0) (product-cong n (λ j → h (suc j)))

binom-zero : ∀ d → binom d 0 ≈ 1#
binom-zero zero = refl
binom-zero (suc d) = refl

-- [d, j] = 0 for j > d.
binom-vanish : ∀ d j → d < j → binom d j ≈ 0#
binom-vanish zero (suc j) _ = refl
binom-vanish (suc d) (suc j) (s≤s d<j) = trans (+-cong (binom-vanish d j d<j) (trans (*-congˡ (binom-vanish d (suc j) (m<n⇒m<1+n d<j))) (zeroʳ _)))
  (+-identityˡ 0#)
  where open import Data.Nat.Properties using (m<n⇒m<1+n)

-- The recursion is the product ∏_{l<d} (1 + qˡX).
pochhammer-product : ∀ d X → pochhammer d X ≈ product d (λ l → 1# + q ^ l * X)
pochhammer-product zero X = refl
pochhammer-product (suc d) X = *-cong (+-congˡ (sym (*-identityˡ X)))
  (trans (pochhammer-product d (q * X)) (product-cong d (λ l → +-congˡ (solve 3 (λ a b c → (a :* (b :* c))  := ((b :* a) :* c)) refl (q ^ l) q X))))

private
  -- The q-Pascal rule on one term of the expansion.
  step : ∀ d X j → term (suc d) X (suc j) ≈ X * term d (q * X) j + term d (q * X) (suc j)
  step d X j = begin
    q ^ (j ℕ.+ tri j) * (binom d j + q * q ^ j * binom d (suc j)) * (X * X ^ j)
      ≈⟨ *-congʳ (*-congʳ (^-homo-* q j (tri j))) ⟩
    q ^ j * q ^ tri j * (binom d j + q * q ^ j * binom d (suc j)) * (X * X ^ j)
      ≈⟨ solve 7 (λ A B b₀ b₁ Q x xj →
           (((A :* B) :* (b₀ :+ ((Q :* A) :* b₁))) :* (x :* xj)) :=
           ((x :* ((B :* b₀) :* (A :* xj))) :+ (((A :* B) :* b₁) :* ((Q :* x) :* (A :* xj)))))
         refl (q ^ j) (q ^ tri j) (binom d j) (binom d (suc j)) q X (X ^ j) ⟩
    X * (q ^ tri j * binom d j * (q ^ j * X ^ j)) + q ^ j * q ^ tri j * binom d (suc j) * (q * X * (q ^ j * X ^ j))
      ≈⟨ +-cong (*-congˡ (*-congˡ (sym (^-distrib-* q X j))))
                (*-cong (*-congʳ (sym (^-homo-* q j (tri j)))) (*-congˡ (sym (^-distrib-* q X j)))) ⟩
    X * term d (q * X) j + term d (q * X) (suc j) ∎

expansion-step : ∀ d X → expansion (suc d) X ≈ (1# + X) * expansion d (q * X)
expansion-step d X = begin
  term (suc d) X 0 + sum (suc d) (λ j → term (suc d) X (suc j))
    ≈⟨ +-cong head (sum-cong (suc d) (step d X)) ⟩
  1# + sum (suc d) (λ j → X * t j + t (suc j))
    ≈⟨ +-congˡ (trans (sum-+ (suc d) (λ j → X * t j) (λ j → t (suc j))) (+-cong (sum-scale (suc d) X t) (sum-last d (λ j → t (suc j))))) ⟩
  1# + (X * S + (Rest + t (suc d)))
    ≈⟨ +-congˡ (+-congˡ (trans (+-congˡ last) (+-identityʳ Rest))) ⟩
  1# + (X * S + Rest)
    ≈⟨ solve 3 (λ x s r → (con 1 :+ ((x :* s) :+ r)) := ((con 1 :+ r) :+ (x :* s))) refl X S Rest ⟩
  (1# + Rest) + X * S
    ≈⟨ +-congʳ (sym (+-congʳ (trans (*-identityʳ _) (trans (*-identityˡ _) (binom-zero d))))) ⟩
  S + X * S
    ≈⟨ sym (trans (distribʳ S 1# X) (+-congʳ (*-identityˡ S))) ⟩
  (1# + X) * S ∎
  where
  t = term d (q * X)
  S = expansion d (q * X)
  Rest = sum d (λ j → t (suc j))
  head : term (suc d) X 0 ≈ 1#
  head = trans (*-identityʳ _) (*-identityˡ 1#)
  last : t (suc d) ≈ 0#
  last = trans (*-congʳ (trans (*-congˡ (binom-vanish d (suc d) (s≤s ≤-refl))) (zeroʳ _))) (zeroˡ _)
    where open import Data.Nat.Properties using (≤-refl)

-- The q-binomial theorem.
q-binomial : ∀ d X → product d (λ l → 1# + q ^ l * X) ≈ expansion d X
q-binomial d X = trans (sym (pochhammer-product d X)) (go d X)
  where
  go : ∀ d X → pochhammer d X ≈ expansion d X
  go zero X = sym (trans (+-identityʳ _) (trans (*-identityʳ _) (*-identityˡ 1#)))
  go (suc d) X = trans (*-congˡ (go d (q * X))) (sym (expansion-step d X))
