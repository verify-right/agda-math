{-# OPTIONS --safe --without-K #-}
-- The carry polynomial of the Frobenius–Witt sum rule.
--
-- For a prime p = n + 1 and 0 < k < p, c(k) = C(p, k)/p is an integer
-- (`Algebra.Frobenius.prime-divides`). In any commutative ring set
--   P_p(x, y) = Σ_{0<k<p} c(k)·xᵏ·y^(p−k)                        (`carry`).
-- Then
--   (x + y)ᵖ = yᵖ + (p·P_p(x, y) + xᵖ)                         (`expansion`),
-- so P_p(x, y) = ((x + y)ᵖ − xᵖ − yᵖ)/p, and P_p is homogeneous of degree p:
--   P_p(h·x, h·y) = hᵖ·P_p(x, y)                               (`homogeneous`),
-- the hypothesis of `Algebra.FrobeniusWitt.SumRule.Torsion`, vanishes at
-- y = 0 (`carry-zeroʳ`), and is symmetric,
--   P_p(x, y) = P_p(y, x)                                      (`symmetric`),
-- by reindexing k ↦ p − k with C(p, k) = C(p, p − k).
-- Reference: K. Saito, "Frobenius–Witt differentials and regularity",
-- Algebra Number Theory 16 (2022), §1 (the polynomial P_p); the
-- expansion is the binomial theorem with p ∣ C(p, k).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Primality using (Prime)
module Algebra.SaitoCarry {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (prime : Prime (suc n)) where

open CommutativeRing R
import Data.Nat.Properties as ℕP
open import Data.Nat.Combinatorics using (_C_; nCn≡1; nCk≡nC[n∸k])
open import Data.Nat.DivMod using (_/_; m*[n/m]≡n)
open import Data.Fin.Base as Fin using (Fin; toℕ; inject₁; fromℕ)
open import Data.Fin.Properties using (toℕ-inject₁; toℕ-fromℕ; toℕ<n)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-assocˡ; ×-assoc-*; ×-congˡ; ×-congʳ; ×-homo-1)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-congʳ; ^-homo-*)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-distrib-*)
import Algebra.Properties.CommutativeSemiring.Binomial commutativeSemiring as Binomial
open import Algebra.Properties.Semiring.Binomial semiring using (binomialTerm)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum; sum-init-last; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Frobenius R using (prime-divides)
open import Relation.Binary.Reasoning.Setoid setoid

p : ℕ
p = suc n

-- The middle exponents 1, …, p − 1.
index : Fin n → ℕ
index i = toℕ (Fin.suc (inject₁ i))

private
  index-< : ∀ i → index i ℕ.< p
  index-< i = P.subst (ℕ._< p) (P.sym (P.cong suc (toℕ-inject₁ i))) (ℕ.s≤s (toℕ<n i))

-- c(k) = C(p, k)/p.
coefficient : ℕ → ℕ
coefficient k = (p C k) / p

coefficient-exact : ∀ i → p ℕ.* coefficient (index i) ≡ p C index i
coefficient-exact i = m*[n/m]≡n (prime-divides prime (index i) (ℕ.s≤s ℕ.z≤n) (index-< i))

monomial : Carrier → Carrier → ℕ → Carrier
monomial x y k = x ^ k * y ^ (p ℕ.∸ k)

carry : Carrier → Carrier → Carrier
carry x y = sum {n} (λ i → coefficient (index i) × monomial x y (index i))

private
  -- m × x = (m × 1)·x, so m × distributes over finite sums.
  ×-sum : ∀ m {k} (g : Fin k → Carrier) → sum (λ i → m × g i) ≈ m × sum g
  ×-sum m {k} g = begin
    sum (λ i → m × g i) ≈⟨ sum-cong-≋ {x = λ i → m × g i} {y = λ i → (m × 1#) * g i} (λ i → scale (g i)) ⟩
    sum (λ i → (m × 1#) * g i) ≈⟨ sym (*-distribˡ-sum (m × 1#) g) ⟩
    (m × 1#) * sum g ≈⟨ sym (scale (sum g)) ⟩
    m × sum g ∎
    where
    scale : ∀ x → m × x ≈ (m × 1#) * x
    scale x = trans (×-congʳ m (sym (*-identityˡ x))) (sym (×-assoc-* m 1# x))

  sum-zero : ∀ m → sum {m} (λ _ → 0#) ≈ 0#
  sum-zero zero = refl
  sum-zero (suc m) = trans (+-identityˡ _) (sum-zero m)

-- (x + y)ᵖ = yᵖ + (p·P_p(x, y) + xᵖ).
expansion : ∀ x y → (x + y) ^ p ≈ y ^ p + (p × carry x y + x ^ p)
expansion x y = begin
  (x + y) ^ p ≈⟨ Binomial.theorem p x y ⟩
  sum t ≈⟨ refl ⟩
  t Fin.zero + sum (λ i → t (Fin.suc i)) ≈⟨ +-cong head (sum-init-last (λ i → t (Fin.suc i))) ⟩
  y ^ p + (sum (λ i → t (Fin.suc (inject₁ i))) + t (Fin.suc (fromℕ n)))
    ≈⟨ +-congˡ (+-cong (trans (sum-cong-≋ {x = λ i → t (Fin.suc (inject₁ i))} {y = λ i → p × g i} middle) (×-sum p g)) last) ⟩
  y ^ p + (p × carry x y + x ^ p) ∎
  where
  t = binomialTerm x y p
  g : Fin n → Carrier
  g i = coefficient (index i) × monomial x y (index i)
  head : t Fin.zero ≈ y ^ p
  head = trans (×-homo-1 _) (*-identityˡ _)
  middle : ∀ i → t (Fin.suc (inject₁ i)) ≈ p × (coefficient (index i) × monomial x y (index i))
  middle i = begin
    (p C index i) × monomial x y (index i) ≈⟨ ×-congˡ (P.sym (coefficient-exact i)) ⟩
    (p ℕ.* coefficient (index i)) × monomial x y (index i) ≈⟨ sym (×-assocˡ _ p (coefficient (index i))) ⟩
    p × (coefficient (index i) × monomial x y (index i)) ∎
  last : t (Fin.suc (fromℕ n)) ≈ x ^ p
  last = begin
    (p C toℕ (Fin.suc (fromℕ n))) × (x ^ toℕ (Fin.suc (fromℕ n)) * y ^ (p ℕ.∸ toℕ (Fin.suc (fromℕ n))))
      ≈⟨ reflexive (P.cong (λ k → (p C k) × (x ^ k * y ^ (p ℕ.∸ k))) (P.cong suc (toℕ-fromℕ n))) ⟩
    (p C p) × (x ^ p * y ^ (n ℕ.∸ n))
      ≈⟨ reflexive (P.cong (λ c → c × (x ^ p * y ^ (n ℕ.∸ n))) (nCn≡1 p)) ⟩
    1 × (x ^ p * y ^ (n ℕ.∸ n))
      ≈⟨ trans (×-homo-1 _) (trans (*-congˡ (reflexive (P.cong (y ^_) (ℕP.n∸n≡0 n)))) (*-identityʳ _)) ⟩
    x ^ p ∎

-- P_p(h·x, h·y) = hᵖ·P_p(x, y).
homogeneous : ∀ h x y → carry (h * x) (h * y) ≈ h ^ p * carry x y
homogeneous h x y = begin
  carry (h * x) (h * y) ≈⟨ sum-cong-≋ {x = λ i → coefficient (index i) × monomial (h * x) (h * y) (index i)} {y = λ i → coefficient (index i) × (h ^ p * monomial x y (index i))} (λ i → ×-congʳ (coefficient (index i)) (term (index i) (ℕP.<⇒≤ (index-< i)))) ⟩
  sum (λ i → coefficient (index i) × (h ^ p * monomial x y (index i))) ≈⟨ sum-cong-≋ {x = λ i → coefficient (index i) × (h ^ p * monomial x y (index i))} {y = λ i → h ^ p * (coefficient (index i) × monomial x y (index i))} (λ i → pull (coefficient (index i)) (monomial x y (index i))) ⟩
  sum (λ i → h ^ p * (coefficient (index i) × monomial x y (index i))) ≈⟨ sym (*-distribˡ-sum (h ^ p) (λ i → coefficient (index i) × monomial x y (index i))) ⟩
  h ^ p * carry x y ∎
  where
  -- (hx)ᵏ(hy)^(p−k) = hᵖ·xᵏy^(p−k) for k ≤ p.
  term : ∀ k → k ℕ.≤ p → monomial (h * x) (h * y) k ≈ h ^ p * monomial x y k
  term k k≤p = begin
    (h * x) ^ k * (h * y) ^ (p ℕ.∸ k) ≈⟨ *-cong (^-distrib-* h x k) (^-distrib-* h y (p ℕ.∸ k)) ⟩
    (h ^ k * x ^ k) * (h ^ (p ℕ.∸ k) * y ^ (p ℕ.∸ k)) ≈⟨ swap (h ^ k) (x ^ k) (h ^ (p ℕ.∸ k)) (y ^ (p ℕ.∸ k)) ⟩
    (h ^ k * h ^ (p ℕ.∸ k)) * (x ^ k * y ^ (p ℕ.∸ k)) ≈⟨ *-congʳ (trans (sym (^-homo-* h k (p ℕ.∸ k))) (reflexive (P.cong (h ^_) (ℕP.m+[n∸m]≡n k≤p)))) ⟩
    h ^ p * monomial x y k ∎
    where
    swap : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
    swap a b c d = begin
      (a * b) * (c * d) ≈⟨ *-assoc a b (c * d) ⟩
      a * (b * (c * d)) ≈⟨ *-congˡ (trans (sym (*-assoc b c d)) (trans (*-congʳ (*-comm b c)) (*-assoc c b d))) ⟩
      a * (c * (b * d)) ≈⟨ sym (*-assoc a c (b * d)) ⟩
      (a * c) * (b * d) ∎
  pull : ∀ m (u : Carrier) → m × (h ^ p * u) ≈ h ^ p * (m × u)
  pull m u = begin
    m × (h ^ p * u) ≈⟨ ×-congʳ m (*-comm _ u) ⟩
    m × (u * h ^ p) ≈⟨ sym (×-assoc-* m u (h ^ p)) ⟩
    (m × u) * h ^ p ≈⟨ *-comm _ _ ⟩
    h ^ p * (m × u) ∎

carry-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → carry x y ≈ carry x′ y′
carry-cong {x} {x′} {y} {y′} x≈ y≈ = sum-cong-≋ {x = λ i → coefficient (index i) × monomial x y (index i)} {y = λ i → coefficient (index i) × monomial x′ y′ (index i)}
  (λ i → ×-congʳ (coefficient (index i)) (*-cong (^-congˡ (index i) x≈) (^-congˡ (p ℕ.∸ index i) y≈)))
  where open import Algebra.Properties.Semiring.Exp semiring using (^-congˡ)

------------------------------------------------------------------------
-- Symmetry: P_p(x, y) = P_p(y, x).

private
  open import Data.Fin.Permutation using (permutation)
  import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM

  -- The index of the opposite position is p − index i.
  index-opposite : ∀ i → index (Fin.opposite i) ≡ p ℕ.∸ index i
  index-opposite i = P.trans (P.cong suc (P.trans (toℕ-inject₁ (Fin.opposite i)) (Data.Fin.Properties.opposite-prop i)))
    (P.trans (P.sym (ℕP.∸-suc (toℕ<n i))) (P.cong (λ t → p ℕ.∸ suc t) (P.sym (toℕ-inject₁ i))))
    where import Data.Fin.Properties

  coefficient-symmetric : ∀ k → k ℕ.≤ p → coefficient (p ℕ.∸ k) ≡ coefficient k
  coefficient-symmetric k k≤p = P.cong (ℕ._/ p) (P.sym (nCk≡nC[n∸k] k≤p))

symmetric : ∀ x y → carry x y ≈ carry y x
symmetric x y = begin
  sum {n} (λ i → coefficient (index i) × monomial x y (index i))
    ≈⟨ sum-cong-≋ {n} (λ i → ×-congʳ (coefficient (index i)) (swap i)) ⟩
  sum {n} (λ i → coefficient (index i) × monomial y x (p ℕ.∸ index i))
    ≈⟨ sum-cong-≋ {n} (λ i → reflexive (P.cong₂ (λ c k → c × monomial y x k)
         (P.trans (P.sym (coefficient-symmetric (index i) (ℕP.<⇒≤ (index-< i)))) (P.cong coefficient (P.sym (index-opposite i))))
         (P.sym (index-opposite i)))) ⟩
  sum {n} (λ i → coefficient (index (Fin.opposite i)) × monomial y x (index (Fin.opposite i)))
    ≈⟨ sym (CM.sum-permute (λ i → coefficient (index i) × monomial y x (index i))
         (permutation Fin.opposite Fin.opposite FPo.opposite-involutive FPo.opposite-involutive)) ⟩
  carry y x ∎
  where
  import Data.Fin.Properties as FPo
  swap : ∀ i → monomial x y (index i) ≈ monomial y x (p ℕ.∸ index i)
  swap i = trans (*-comm _ _) (reflexive (P.cong (λ e → y ^ (p ℕ.∸ index i) * x ^ e) (P.sym (ℕP.m∸[m∸n]≡n (ℕP.<⇒≤ (index-< i))))))

-- P_p(x, 0) = 0: every monomial of P_p contains y.
carry-zeroʳ : ∀ x → carry x 0# ≈ 0#
carry-zeroʳ x = trans (sum-cong-≋ {n} {x = λ i → coefficient (index i) × monomial x 0# (index i)} {y = λ _ → 0#} term) (sum-zero n)
  where
  ×-zero : ∀ m → m × 0# ≈ 0#
  ×-zero zero = refl
  ×-zero (suc m) = trans (+-identityˡ _) (×-zero m)
  term : ∀ i → coefficient (index i) × monomial x 0# (index i) ≈ 0#
  term i = trans (×-congʳ (coefficient (index i))
      (trans (*-congˡ (reflexive (P.cong (0# ^_) (ℕP.∸-suc (ℕP.≤-pred (index-< i)))))) (trans (*-congˡ (zeroˡ _)) (zeroʳ _))))
    (×-zero (coefficient (index i)))
