{-# OPTIONS --safe --without-K #-}
-- Reducing a uniform element of {0, …, N − 1} modulo m.
--
-- Write m = r + t and N = q·m + r (0 ≤ r < m when t > 0). The residue j
-- has c_j = q + [j < r] preimages (`fibre`): r residues have q + 1, the
-- other t have q. Cross-multiplied exact laws of p_j = c_j / N:
--   Σ c_j = N                                      (`mass`)
--   Σ_j |m·c_j − N| = 2rt, so TV(p, U_m) = rt/(mN)  (`deviation`)
--   m·Σ c_j² = N² + rt, so Σ p_j² = 1/m + rt/(mN²)  (`collision`)
--   Σ_{j ∈ A} c_j = q·|A| + |A ∩ [0, r)|            (`event`)
-- Accepting only x < q·m, every residue has q preimages (`accepted`).
-- Here TV is half the L¹ distance; the divisions are left to the reader of
-- these identities, so no rational arithmetic is needed.
-- Provenance: agda-hash-signatures 73cf497,
--   src/HashSignatures/BalancedModulo.agda (`small-fibre`, `large-fibre`),
--   src/HashSignatures/BalancedCounts.agda (`balanced-mass`,
--   `balanced-energy`, `absolute-deviation-sum`): the same counts and
--   algebra, here combined into statements about the fibres of x mod m.
-- Source: ePrint 2025/1332, Appendix A.
module NumberTheory.BalancedResidue where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_%_; m<n⇒m%n≡m; [m+kn]%n≡m%n)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable using (dec-false; dec-true)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import NumberTheory.KernelCount using (count; count-cong; count-split; total; total-cong)

[_] : Bool → ℕ
[ b ] = if b then 1 else 0

-- [j < r].
below : ℕ → ℕ → ℕ
below r j = [ does (j <? r) ]

------------------------------------------------------------------------
-- Counting one value

private
  absent : ∀ k j → k ≤ j → count k (λ x → does (x ≟ j)) ≡ 0
  absent zero j _ = refl
  absent (suc k) j k<j = cong₂ _+_ (absent k j (<⇒≤ k<j))
    (cong [_] (dec-false (k ≟ j) (λ e → <-irrefl e k<j)))

  present : ∀ k j → j < k → count k (λ x → does (x ≟ j)) ≡ 1
  present (suc k) j j<k with k ≟ j in eq
  ... | yes refl = trans (cong₂ _+_ (absent k k ≤-refl) (cong [_] (cong does eq))) refl
  ... | no k≢j = trans (cong₂ _+_ (present k j (≤∧≢⇒< (≤-pred j<k) (λ e → k≢j (sym e)))) (cong [_] (cong does eq))) refl

  once : ∀ k j → count k (λ x → does (x ≟ j)) ≡ below k j
  once k j with j <? k in eq
  ... | yes j<k = trans (present k j j<k) (sym (cong [_] (cong does eq)))
  ... | no j≮k = trans (absent k j (≮⇒≥ j≮k)) (sym (cong [_] (cong does eq)))

------------------------------------------------------------------------
-- Fibres of x ↦ x mod m

module _ (m : ℕ) .{{_ : NonZero m}} where

  P : ℕ → ℕ → Bool
  P j x = does (x % m ≟ j)

  private
    shift : ∀ j x → P j (m + x) ≡ P j x
    shift j x = cong (λ y → does (y ≟ j)) (trans (cong (_% m) (trans (+-comm m x) (cong (x +_) (sym (*-identityˡ m))))) ([m+kn]%n≡m%n x 1 m))

    small : ∀ j x → x < m → P j x ≡ does (x ≟ j)
    small j x x<m = cong (λ y → does (y ≟ j)) (m<n⇒m%n≡m x<m)

  -- Rejection sampling: accepting x < q·m, each residue j < m has exactly
  -- q accepted preimages, so the accepted residue is uniform.
  accepted : ∀ q j → j < m → count (q * m) (P j) ≡ q
  accepted zero j _ = refl
  accepted (suc q) j j<m = begin
    count (m + q * m) (P j)                           ≡⟨ count-split m (q * m) (P j) ⟩
    count m (P j) + count (q * m) (λ x → P j (m + x))  ≡⟨ cong₂ _+_ (trans (count-cong m (small j)) (present m j j<m)) (trans (count-cong (q * m) (λ x _ → shift j x)) (accepted q j j<m)) ⟩
    suc q ∎
    where open ≡-Reasoning

  -- #{x < q·m + r : x mod m = j} = q + [j < r] for j < m and r ≤ m.
  fibre : ∀ q r j → r ≤ m → j < m → count (q * m + r) (P j) ≡ q + below r j
  fibre q r j r≤m j<m = begin
    count (q * m + r) (P j)                               ≡⟨ count-split (q * m) r (P j) ⟩
    count (q * m) (P j) + count r (λ x → P j (q * m + x))  ≡⟨ cong₂ _+_ (accepted q j j<m) (trans (count-cong r residual) (once r j)) ⟩
    q + below r j ∎
    where
    open ≡-Reasoning
    residual : ∀ x → x < r → P j (q * m + x) ≡ does (x ≟ j)
    residual x x<r = trans (cong (λ y → does (y ≟ j)) (cong (_% m) (+-comm (q * m) x))) (trans (cong (λ y → does (y ≟ j)) ([m+kn]%n≡m%n x q m)) (small j x (<-≤-trans x<r r≤m)))

------------------------------------------------------------------------
-- Exact laws of the fibre sizes c_j = q + [j < r], with m = r + t

private
  as-total : ∀ k (A : ℕ → Bool) → count k A ≡ total k (λ x → [ A x ])
  as-total zero A = refl
  as-total (suc k) A = cong (_+ [ A k ]) (as-total k A)

  total-+ : ∀ k f g → total k (λ x → f x + g x) ≡ total k f + total k g
  total-+ zero f g = refl
  total-+ (suc k) f g = trans (cong (_+ (f k + g k)) (total-+ k f g)) (lemma (total k f) (total k g) (f k) (g k))
    where lemma : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
          lemma = solve-∀

  total-scale : ∀ k q f → total k (λ x → q * f x) ≡ q * total k f
  total-scale zero q f = sym (*-zeroʳ q)
  total-scale (suc k) q f = trans (cong (_+ q * f k) (total-scale k q f)) (sym (*-distribˡ-+ q _ _))

  total-zero : ∀ k → total k (λ _ → 0) ≡ 0
  total-zero zero = refl
  total-zero (suc k) = trans (+-identityʳ _) (total-zero k)

  total-cong″ : ∀ k {f h : ℕ → ℕ} → (∀ x → x < k → f x ≡ h x) → total k f ≡ total k h
  total-cong″ zero e = refl
  total-cong″ (suc k) e = cong₂ _+_ (total-cong″ k (λ x x<k → e x (m<n⇒m<1+n x<k))) (e k ≤-refl)

  below-true : ∀ {r j} → j < r → below r j ≡ 1
  below-true {r} {j} j<r = cong [_] (dec-true (j <? r) j<r)

  below-false : ∀ {r j} → r ≤ j → below r j ≡ 0
  below-false {r} {j} r≤j = cong [_] (dec-false (j <? r) (λ j<r → <⇒≱ j<r r≤j))

  total-split : ∀ a b f → total (a + b) f ≡ total a f + total b (λ x → f (a + x))
  total-split a zero f = trans (cong (λ t → total t f) (+-identityʳ a)) (sym (+-identityʳ _))
  total-split a (suc b) f = trans (cong (λ t → total t f) (+-suc a b))
    (trans (cong (_+ f (a + b)) (total-split a b f)) (+-assoc (total a f) _ _))

  total-const : ∀ k c → total k (λ _ → c) ≡ k * c
  total-const zero c = refl
  total-const (suc k) c = trans (cong (_+ c) (total-const k c)) (+-comm (k * c) c)

  -- Σ_{j < r+t} g([j < r]) = r·g(true) + t·g(false).
  two-values : ∀ r t (g : Bool → ℕ) → total (r + t) (λ j → g (does (j <? r))) ≡ r * g true + t * g false
  two-values r t g = trans (total-split r t _) (cong₂ _+_
    (trans (total-cong′ r (λ j j<r → cong g (is-true j<r))) (total-const r (g true)))
    (trans (total-cong′ t (λ x _ → cong g (is-false (m≤m+n r x)))) (total-const t (g false))))
    where
    is-true : ∀ {j} → j < r → does (j <? r) ≡ true
    is-true {j} j<r = dec-true (j <? r) j<r
    is-false : ∀ {j} → r ≤ j → does (j <? r) ≡ false
    is-false {j} r≤j = dec-false (j <? r) (λ j<r → <⇒≱ j<r r≤j)
    total-cong′ : ∀ k {f h : ℕ → ℕ} → (∀ x → x < k → f x ≡ h x) → total k f ≡ total k h
    total-cong′ zero e = refl
    total-cong′ (suc k) e = cong₂ _+_ (total-cong′ k (λ x x<k → e x (m<n⇒m<1+n x<k))) (e k ≤-refl)

module Laws (q r t : ℕ) where
  m N : ℕ
  m = r + t
  N = q * m + r

  c : ℕ → ℕ
  c j = q + below r j

  mass : total m c ≡ N
  mass = trans (two-values r t (λ b → q + [ b ])) (lemma q r t)
    where lemma : ∀ q r t → r * (q + 1) + t * (q + 0) ≡ q * (r + t) + r
          lemma = solve-∀

  deviation : total m (λ j → ∣ m * c j - N ∣) ≡ 2 * r * t
  deviation = trans (two-values r t (λ b → ∣ m * (q + [ b ]) - N ∣))
    (trans (cong₂ (λ x y → r * x + t * y) high low) (lemma r t))
    where
    high : ∣ m * (q + 1) - N ∣ ≡ t
    high = trans (cong₂ ∣_-_∣ (e₁ q r t) refl) (m+n∸m≡n′ (q * (r + t) + r) t)
      where e₁ : ∀ q r t → (r + t) * (q + 1) ≡ (q * (r + t) + r) + t
            e₁ = solve-∀
            m+n∸m≡n′ : ∀ a b → ∣ a + b - a ∣ ≡ b
            m+n∸m≡n′ a b = trans (∣-∣-comm (a + b) a) (trans (cong ∣ a -_∣ refl) (trans (m≤n⇒∣m-n∣≡n∸m (m≤m+n a b)) (m+n∸m≡n a b)))
    low : ∣ m * (q + 0) - N ∣ ≡ r
    low = trans (cong₂ ∣_-_∣ (e₂ q r t) refl) (trans (m≤n⇒∣m-n∣≡n∸m (m≤m+n (q * (r + t)) r)) (m+n∸m≡n (q * (r + t)) r))
      where e₂ : ∀ q r t → (r + t) * (q + 0) ≡ q * (r + t)
            e₂ = solve-∀
    lemma : ∀ r t → r * t + t * r ≡ 2 * r * t
    lemma = solve-∀

  collision : m * total m (λ j → c j * c j) ≡ N * N + r * t
  collision = trans (cong (m *_) (two-values r t (λ b → (q + [ b ]) * (q + [ b ])))) (lemma q r t)
    where lemma : ∀ q r t → (r + t) * (r * ((q + 1) * (q + 1)) + t * ((q + 0) * (q + 0))) ≡ (q * (r + t) + r) * (q * (r + t) + r) + r * t
          lemma = solve-∀

  event : ∀ (A : ℕ → Bool) → total m (λ j → if A j then c j else 0) ≡ q * count m A + count r A
  event A = begin
    total m (λ j → if A j then c j else 0)
      ≡⟨ total-cong m pointwise ⟩
    total m (λ j → q * [ A j ] + [ A j ] * below r j)
      ≡⟨ total-+ m (λ j → q * [ A j ]) (λ j → [ A j ] * below r j) ⟩
    total m (λ j → q * [ A j ]) + total m (λ j → [ A j ] * below r j)
      ≡⟨ cong₂ _+_ (trans (total-scale m q (λ j → [ A j ])) (cong (q *_) (sym (as-total m A)))) restricted ⟩
    q * count m A + count r A ∎
    where
    open ≡-Reasoning
    pointwise : ∀ j → (if A j then c j else 0) ≡ q * [ A j ] + [ A j ] * below r j
    pointwise j with A j
    ... | true = lemma q (below r j)
      where lemma : ∀ q b → q + b ≡ q * 1 + 1 * b
            lemma = solve-∀
    ... | false = lemma q
      where lemma : ∀ q → 0 ≡ q * 0 + 0 * 0
            lemma = solve-∀
    restricted : total m (λ j → [ A j ] * below r j) ≡ count r A
    restricted = trans (total-split r t (λ j → [ A j ] * below r j)) (trans (cong₂ _+_
        (trans (total-cong″ r (λ j j<r → trans (cong ([ A j ] *_) (below-true j<r)) (*-identityʳ _))) (sym (as-total r A)))
        (trans (total-cong″ t (λ x _ → trans (cong ([ A (r + x) ] *_) (below-false (m≤m+n r x))) (*-zeroʳ [ A (r + x) ]))) (total-zero t)))
      (+-identityʳ _))
