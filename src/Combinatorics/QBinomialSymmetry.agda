{-# OPTIONS --safe --without-K #-}
-- The second q-Pascal rule and the symmetry of Gaussian binomials.
--
-- From the defining rule [m+1, k+1] = [m, k] + q^(k+1)·[m, k+1] of
-- `Combinatorics.QBinomial.binom`, in any commutative semiring:
--   * `pascal′`: [m+1, k+1] = q^(m−k)·[m, k] + [m, k+1];
--   * `diagonal`: [m, m] = 1;
--   * `symmetric`: [m, k] = [m, m − k] for k ≤ m.
-- `pascal′` is proved by induction on m. In the step both sides expand into
-- the same four terms once q^(k+2)·q^(m−k−1) = q^(m−k)·q^(k+1) is known;
-- when k ≥ m that product multiplies [m, k+1] = 0. Symmetry follows by
-- comparing the two rules.
-- Reference: G. E. Andrews, The Theory of Partitions, Addison–Wesley
--   1976, (3.3.3) and (3.3.4); Proposition 1.7.3 in R. P. Stanley,
--   Enumerative Combinatorics, Vol. 1, 2nd ed., CUP 2012.
open import Algebra.Bundles using (CommutativeSemiring)
module Combinatorics.QBinomialSymmetry {c ℓ} (R : CommutativeSemiring c ℓ) (q : CommutativeSemiring.Carrier R) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*; ^-congʳ)
open import Combinatorics.QBinomial R q using (binom; binom-zero; binom-vanish)
open import Ring.NaturalSolver R using (solve; _:=_; _:+_; _:*_; con)

private
  -- q^(k+2)·q^(m−(k+1))·[m, k+1] = q^(m−k)·q^(k+1)·[m, k+1].
  exponents : ∀ m k → q ^ suc (suc k) * q ^ (m ∸ suc k) * binom m (suc k) ≈ q ^ (m ∸ k) * q ^ suc k * binom m (suc k)
  exponents m k with suc k ℕP.≤? m
  ... | yes k<m = *-congʳ (trans (sym (^-homo-* q (suc (suc k)) (m ∸ suc k)))
                    (trans (^-congʳ q same) (^-homo-* q (m ∸ k) (suc k))))
    where
    same : suc (suc k) ℕ.+ (m ∸ suc k) ≡ (m ∸ k) ℕ.+ suc k
    same = P.trans (P.cong suc (ℕP.m+[n∸m]≡n k<m))
             (P.sym (P.trans (ℕP.+-suc (m ∸ k) k) (P.cong suc (ℕP.m∸n+n≡m (ℕP.<⇒≤ k<m)))))
  ... | no k≮m = trans (*-congˡ zero′) (trans (zeroʳ _) (sym (trans (*-congˡ zero′) (zeroʳ _))))
    where zero′ = binom-vanish m (suc k) (ℕP.≰⇒> k≮m)

pascal′ : ∀ m k → binom (suc m) (suc k) ≈ q ^ (m ∸ k) * binom m k + binom m (suc k)
pascal′ zero zero = solve 1 (λ q → con 1 :+ q :* con 1 :* con 0 := con 1 :* con 1 :+ con 0) refl q
pascal′ zero (suc k) = trans (+-congʳ refl) (solve 2 (λ a b → con 0 :+ a :* con 0 := b :* con 0 :+ con 0) refl (q ^ suc (suc k)) (q ^ 0))
pascal′ (suc m) zero = begin
  binom (suc m) 0 + q ^ 1 * binom (suc m) 1
    ≈⟨ +-congˡ (*-congˡ (pascal′ m zero)) ⟩
  1# + q ^ 1 * (q ^ m * binom m 0 + binom m 1)
    ≈⟨ +-congˡ (*-congˡ (+-congʳ (*-congˡ (binom-zero m)))) ⟩
  1# + q ^ 1 * (q ^ m * 1# + binom m 1)
    ≈⟨ solve 3 (λ q a b → con 1 :+ q :* con 1 :* (a :* con 1 :+ b) := q :* a :* con 1 :+ (con 1 :+ q :* con 1 :* b)) refl q (q ^ m) (binom m 1) ⟩
  q ^ suc m * 1# + (1# + q ^ 1 * binom m 1)
    ≈⟨ +-congʳ (*-congˡ (sym (binom-zero (suc m)))) ⟩
  q ^ suc m * binom (suc m) 0 + (1# + q ^ 1 * binom m 1)
    ≈⟨ +-congˡ (+-congʳ (sym (binom-zero m))) ⟩
  q ^ suc m * binom (suc m) 0 + binom (suc m) 1 ∎
pascal′ (suc m) (suc k) = begin
  binom (suc m) (suc k) + q ^ suc (suc k) * binom (suc m) (suc (suc k))
    ≈⟨ +-cong (pascal′ m k) (*-congˡ (pascal′ m (suc k))) ⟩
  (a * B₀ + B₁) + s * (t * B₁ + B₂)
    ≈⟨ solve 6 (λ a B₀ B₁ s t B₂ → (a :* B₀ :+ B₁) :+ s :* (t :* B₁ :+ B₂) := a :* B₀ :+ B₁ :+ (s :* t :* B₁) :+ s :* B₂) refl a B₀ B₁ s t B₂ ⟩
  a * B₀ + B₁ + (s * t * B₁) + s * B₂
    ≈⟨ +-congʳ (+-congˡ (exponents m k)) ⟩
  a * B₀ + B₁ + (a * u * B₁) + s * B₂
    ≈⟨ solve 6 (λ a B₀ B₁ u s B₂ → a :* B₀ :+ B₁ :+ (a :* u :* B₁) :+ s :* B₂ := a :* (B₀ :+ u :* B₁) :+ (B₁ :+ s :* B₂)) refl a B₀ B₁ u s B₂ ⟩
  q ^ (m ∸ k) * binom (suc m) (suc k) + binom (suc m) (suc (suc k)) ∎
  where
  a = q ^ (m ∸ k)
  s = q ^ suc (suc k)
  t = q ^ (m ∸ suc k)
  u = q ^ suc k
  B₀ = binom m k
  B₁ = binom m (suc k)
  B₂ = binom m (suc (suc k))

diagonal : ∀ m → binom m m ≈ 1#
diagonal zero = refl
diagonal (suc m) = trans (+-cong (diagonal m) (trans (*-congˡ (binom-vanish m (suc m) (ℕP.n<1+n m))) (zeroʳ _))) (+-identityʳ 1#)

symmetric : ∀ m k → k ≤ m → binom m k ≈ binom m (m ∸ k)
symmetric zero zero _ = refl
symmetric (suc m) zero _ = sym (diagonal (suc m))
symmetric (suc m) (suc k) (s≤s k≤m) with m ∸ k in eq
... | zero = trans (P.subst (λ j → binom (suc j) (suc k) ≈ binom (suc k) (suc k)) k≡m refl) (diagonal (suc k))
  where k≡m = ℕP.≤-antisym k≤m (ℕP.m∸n≡0⇒m≤n eq)
... | suc i = begin
  binom m k + q ^ suc k * binom m (suc k)
    ≈⟨ +-cong (trans (symmetric m k k≤m) (reflexive (P.cong (binom m) eq)))
              (*-cong (reflexive (P.cong (q ^_) (P.sym top))) (trans (symmetric m (suc k) k<m) (reflexive (P.cong (binom m) i≡)))) ⟩
  binom m (suc i) + q ^ (m ∸ i) * binom m i
    ≈⟨ +-comm _ _ ⟩
  q ^ (m ∸ i) * binom m i + binom m (suc i)
    ≈⟨ pascal′ m i ⟨
  binom (suc m) (suc i) ∎
  where
  k<m : suc k ≤ m
  k<m = ℕP.m∸n≢0⇒n<m (λ z → ℕP.0≢1+n (P.trans (P.sym z) eq))
  i≡ : m ∸ suc k ≡ i
  i≡ = P.trans (P.sym (ℕP.pred[m∸n]≡m∸[1+n] m k)) (P.cong ℕ.pred eq)
  top : m ∸ i ≡ suc k
  top = P.trans (P.cong (m ∸_) (P.sym i≡)) (ℕP.m∸[m∸n]≡n k<m)
