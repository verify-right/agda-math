{-# OPTIONS --safe --without-K #-}
-- Gaussian inversion (Möbius inversion on the lattice of subspaces, graded
-- by dimension). In a commutative ring with an element q, put
-- μ(k) = (−1)^k q^(k(k−1)/2). Then (`inverse`)
--
--   Σ_{k≤m} μ(m−k)·[m, k]·[k, j] = 1 if j = m, and 0 otherwise,
--
-- so for sequences A, B (`inversion`):
--   A_m = Σ_{k≤m} [m, k]·B_k for all m   implies
--   B_m = Σ_{k≤m} μ(m−k)·[m, k]·A_k.
-- Proof: terms with k < j vanish; for k = j + a the flag identity
-- (`Combinatorics.QBinomialFlag`) gives [m, j+a][j+a, j] = [m, j][m−j, a],
-- and Σ_a μ(n−a)[n, a] = Σ_a μ(a)[n, a] (reflect a ↦ n − a and use
-- symmetry), which is [n = 0] by `Combinatorics.QBinomialAlternating`.
-- Over F_q, with A_m = #(subspaces-related counts), this is Möbius
-- inversion in the subspace lattice.
-- Reference: R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed.,
--   CUP 2012, Example 3.10.2 and Section 3.7 (Möbius inversion);
--   G. E. Andrews, The Theory of Partitions, 1976, Chapter 3.
open import Algebra.Bundles using (CommutativeRing)
module Combinatorics.GaussianInversion {c ℓ} (R : CommutativeRing c ℓ) (q : CommutativeRing.Carrier R) where

open CommutativeRing R hiding (zero) renaming (_+_ to _⊕_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (yes; no; does)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-split; sum-zero; sum-last; sum-swap; sum-scaleˡ; sum-scaleʳ)
open import Combinatorics.QBinomial commutativeSemiring q using (binom; binom-vanish; tri; term; expansion)
open import Combinatorics.QBinomialSymmetry commutativeSemiring q using (symmetric; diagonal)
open import Combinatorics.QBinomialFlag commutativeSemiring q using (flag)
open import Combinatorics.QBinomialAlternating R q using (alternating; alternating-zero; alternating-suc)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; con)

μ : ℕ → Carrier
μ k = q ^ tri k * (- 1#) ^ k

-- Kronecker delta on ℕ.
δ : ℕ → ℕ → Carrier
δ zero zero = 1#
δ zero (suc _) = 0#
δ (suc _) zero = 0#
δ (suc m) (suc j) = δ m j

δ-same : ∀ m → δ m m ≈ 1#
δ-same zero = refl
δ-same (suc m) = δ-same m

δ-diff : ∀ {m j} → m ≢ j → δ m j ≈ 0#
δ-diff {zero} {zero} ne = ⊥-elim (ne P.refl)
δ-diff {zero} {suc j} ne = refl
δ-diff {suc m} {zero} ne = refl
δ-diff {suc m} {suc j} ne = δ-diff (λ e → ne (P.cong suc e))

private
  sum-cong< : ∀ n {f g : ℕ → Carrier} → (∀ j → j < n → f j ≈ g j) → sum n f ≈ sum n g
  sum-cong< zero h = refl
  sum-cong< (suc n) h = +-cong (h 0 (s≤s z≤n)) (sum-cong< n (λ j j<n → h (suc j) (s≤s j<n)))

  -- Σ_{a≤n} f(a) = Σ_{a≤n} f(n − a).
  reverse : ∀ n f → sum (suc n) f ≈ sum (suc n) (λ a → f (n ∸ a))
  reverse zero f = refl
  reverse (suc n) f = begin
    f 0 ⊕ sum (suc n) (λ a → f (suc a))
      ≈⟨ +-congˡ (reverse n (λ a → f (suc a))) ⟩
    f 0 ⊕ sum (suc n) (λ a → f (suc (n ∸ a)))
      ≈⟨ +-comm _ _ ⟩
    sum (suc n) (λ a → f (suc (n ∸ a))) ⊕ f 0
      ≈⟨ +-cong (sum-cong< (suc n) (λ a a≤n → reflexive (P.cong f (P.sym (ℕP.+-∸-assoc 1 (ℕP.≤-pred a≤n))))))
                (reflexive (P.cong f (P.sym (ℕP.n∸n≡0 (suc n))))) ⟩
    sum (suc n) (λ a → f (suc n ∸ a)) ⊕ f (suc n ∸ suc n)
      ≈⟨ sum-last (suc n) (λ a → f (suc n ∸ a)) ⟨
    sum (suc (suc n)) (λ a → f (suc n ∸ a)) ∎

  -- Σ_{a≤n} μ(n−a)[n, a] = [n = 0].
  reflected : ∀ n → sum (suc n) (λ a → μ (n ∸ a) * binom n a) ≈ alternating n
  reflected n = trans (reverse n (λ a → μ (n ∸ a) * binom n a)) (sum-cong< (suc n) λ a a≤n → begin
    μ (n ∸ (n ∸ a)) * binom n (n ∸ a)
      ≈⟨ *-cong (reflexive (P.cong μ (ℕP.m∸[m∸n]≡n (ℕP.≤-pred a≤n)))) (sym (symmetric n a (ℕP.≤-pred a≤n))) ⟩
    μ a * binom n a
      ≈⟨ solve 3 (λ t s b → t :* s :* b := t :* b :* s) refl (q ^ tri a) ((- 1#) ^ a) (binom n a) ⟩
    term n (- 1#) a ∎)

------------------------------------------------------------------------
-- The inverse matrix

inner : ℕ → ℕ → Carrier
inner m j = sum (suc m) (λ k → μ (m ∸ k) * binom m k * binom k j)

private
  -- For m = j + n: inner m j = [m, j]·Σ_{a≤n} μ(n−a)[n, a].
  shifted : ∀ j n → inner (j + n) j ≈ binom (j + n) j * alternating n
  shifted j n = begin
    sum (suc (j + n)) f
      ≈⟨ reflexive (P.cong (λ t → sum t f) (P.sym (ℕP.+-suc j n))) ⟩
    sum (j + suc n) f
      ≈⟨ sum-split j (suc n) f ⟩
    sum j f ⊕ sum (suc n) (λ a → f (j + a))
      ≈⟨ +-cong (trans (sum-cong< j {f = f} (λ k k<j → trans (*-congˡ (binom-vanish k j k<j)) (zeroʳ _))) (sum-zero j))
                (sum-cong< (suc n) (λ a a≤n → step a (ℕP.≤-pred a≤n))) ⟩
    0# ⊕ sum (suc n) (λ a → binom (j + n) j * (μ (n ∸ a) * binom n a))
      ≈⟨ trans (+-identityˡ _) (sum-scaleˡ (suc n) (binom (j + n) j) (λ a → μ (n ∸ a) * binom n a)) ⟩
    binom (j + n) j * sum (suc n) (λ a → μ (n ∸ a) * binom n a)
      ≈⟨ *-congˡ (reflected n) ⟩
    binom (j + n) j * alternating n ∎
    where
    f = λ k → μ ((j + n) ∸ k) * binom (j + n) k * binom k j
    step : ∀ a → a ≤ n → f (j + a) ≈ binom (j + n) j * (μ (n ∸ a) * binom n a)
    step a a≤n = begin
      μ ((j + n) ∸ (j + a)) * binom (j + n) (j + a) * binom (j + a) j
        ≈⟨ *-congʳ (*-congʳ (reflexive (P.cong μ (ℕP.[m+n]∸[m+o]≡n∸o j n a)))) ⟩
      μ (n ∸ a) * binom (j + n) (j + a) * binom (j + a) j
        ≈⟨ *-assoc _ _ _ ⟩
      μ (n ∸ a) * (binom (j + n) (j + a) * binom (j + a) j)
        ≈⟨ *-congˡ (trans (*-congʳ (reflexive (P.cong (λ t → binom t (j + a)) e))) (flag j a (n ∸ a))) ⟩
      μ (n ∸ a) * (binom (j + a + (n ∸ a)) j * binom (a + (n ∸ a)) a)
        ≈⟨ *-congˡ (*-cong (reflexive (P.cong (λ t → binom t j) (P.sym e))) (reflexive (P.cong (λ t → binom t a) (ℕP.m+[n∸m]≡n a≤n)))) ⟩
      μ (n ∸ a) * (binom (j + n) j * binom n a)
        ≈⟨ solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl (μ (n ∸ a)) (binom (j + n) j) (binom n a) ⟩
      binom (j + n) j * (μ (n ∸ a) * binom n a) ∎
      where
      e : j + n ≡ j + a + (n ∸ a)
      e = P.trans (P.cong (j +_) (P.sym (ℕP.m+[n∸m]≡n a≤n))) (P.sym (ℕP.+-assoc j a (n ∸ a)))

inverse : ∀ m j → inner m j ≈ δ m j
inverse m j with m ℕP.≟ j
... | yes P.refl = trans (begin
  inner m m                            ≈⟨ reflexive (P.cong (λ t → inner t m) (P.sym (ℕP.+-identityʳ m))) ⟩
  inner (m + 0) m                      ≈⟨ shifted m 0 ⟩
  binom (m + 0) m * alternating 0      ≈⟨ *-cong (trans (reflexive (P.cong (λ t → binom t m) (ℕP.+-identityʳ m))) (diagonal m)) alternating-zero ⟩
  1# * 1#                              ≈⟨ *-identityˡ 1# ⟩
  1# ∎) (sym (δ-same m))
... | no m≢j with ℕP.≤-total j m
...   | inj₁ j≤m = trans (begin
  inner m j                                     ≈⟨ reflexive (P.cong (λ t → inner t j) (P.sym e)) ⟩
  inner (j + suc n) j                           ≈⟨ shifted j (suc n) ⟩
  binom (j + suc n) j * alternating (suc n)     ≈⟨ trans (*-congˡ (alternating-suc n)) (zeroʳ _) ⟩
  0# ∎) (sym (δ-diff m≢j))
  where
  n = ℕ.pred (m ∸ j)
  e : j + suc n ≡ m
  e = P.trans (P.cong (j +_) (ℕP.suc-pred (m ∸ j) {{ℕ.≢-nonZero (λ z → m≢j (ℕP.≤-antisym (ℕP.m∸n≡0⇒m≤n z) j≤m))}})) (ℕP.m+[n∸m]≡n j≤m)
...   | inj₂ m≤j = trans (trans (sum-cong< (suc m) {f = λ k → μ (m ∸ k) * binom m k * binom k j} (λ k k≤m → trans (*-congˡ (binom-vanish k j (ℕP.≤-<-trans (ℕP.≤-pred k≤m) m<j))) (zeroʳ _))) (sum-zero (suc m))) (sym (δ-diff m≢j))
  where
  m<j = ℕP.≤∧≢⇒< m≤j m≢j

------------------------------------------------------------------------
-- Inversion of sequences

private
  -- Extending a sum by terms that vanish.
  extend : ∀ k m → k ≤ m → (g : ℕ → Carrier) → (∀ j → k < j → g j ≈ 0#) → sum (suc k) g ≈ sum (suc m) g
  extend k m k≤m g z = sym (begin
    sum (suc m) g
      ≈⟨ reflexive (P.cong (λ t → sum t g) (P.sym (P.cong suc (ℕP.m+[n∸m]≡n k≤m)))) ⟩
    sum (suc k + (m ∸ k)) g
      ≈⟨ sum-split (suc k) (m ∸ k) g ⟩
    sum (suc k) g ⊕ sum (m ∸ k) (λ j → g (suc k + j))
      ≈⟨ +-congˡ (trans (sum-cong (m ∸ k) (λ j → z (suc k + j) (s≤s (ℕP.m≤m+n k j)))) (sum-zero (m ∸ k))) ⟩
    sum (suc k) g ⊕ 0#
      ≈⟨ +-identityʳ _ ⟩
    sum (suc k) g ∎)

  pick : ∀ m (B : ℕ → Carrier) → sum (suc m) (λ j → δ m j * B j) ≈ B m
  pick m B = begin
    sum (suc m) (λ j → δ m j * B j)
      ≈⟨ sum-last m (λ j → δ m j * B j) ⟩
    sum m (λ j → δ m j * B j) ⊕ δ m m * B m
      ≈⟨ +-cong (trans (sum-cong< m (λ j j<m → trans (*-congʳ (δ-diff (λ e → ℕP.<-irrefl (P.sym e) j<m))) (zeroˡ _))) (sum-zero m))
                (trans (*-congʳ (δ-same m)) (*-identityˡ _)) ⟩
    0# ⊕ B m
      ≈⟨ +-identityˡ _ ⟩
    B m ∎

inversion : (A B : ℕ → Carrier) → (∀ m → A m ≈ sum (suc m) (λ k → binom m k * B k)) →
  ∀ m → sum (suc m) (λ k → μ (m ∸ k) * binom m k * A k) ≈ B m
inversion A B hyp m = begin
  sum (suc m) (λ k → w k * A k)
    ≈⟨ sum-cong< (suc m) {f = λ k → w k * A k} (λ k k≤m → *-congˡ (trans (hyp k)
         (extend k m (ℕP.≤-pred k≤m) (λ j → binom k j * B j) (λ j k<j → trans (*-congʳ (binom-vanish k j k<j)) (zeroˡ _))))) ⟩
  sum (suc m) (λ k → w k * sum (suc m) (λ j → binom k j * B j))
    ≈⟨ sum-cong (suc m) (λ k → sym (sum-scaleˡ (suc m) (w k) (λ j → binom k j * B j))) ⟩
  sum (suc m) (λ k → sum (suc m) (λ j → w k * (binom k j * B j)))
    ≈⟨ sum-swap (suc m) (suc m) (λ k j → w k * (binom k j * B j)) ⟩
  sum (suc m) (λ j → sum (suc m) (λ k → w k * (binom k j * B j)))
    ≈⟨ sum-cong (suc m) (λ j → trans (sum-cong (suc m) (λ k → sym (*-assoc (w k) (binom k j) (B j)))) (sum-scaleʳ (suc m) (B j) (λ k → w k * binom k j))) ⟩
  sum (suc m) (λ j → inner m j * B j)
    ≈⟨ sum-cong (suc m) {f = λ j → inner m j * B j} (λ j → *-congʳ (inverse m j)) ⟩
  sum (suc m) (λ j → δ m j * B j)
    ≈⟨ pick m B ⟩
  B m ∎
  where
  w : ℕ → Carrier
  w k = μ (m ∸ k) * binom m k
