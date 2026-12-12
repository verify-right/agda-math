{-# OPTIONS --safe --without-K #-}
-- Certified integer k-th roots by bisection.
--
-- For k ≥ 1, the integer k-th root of n is the r with r^k ≤ n < (r+1)^k
-- (`Root`). It is unique (`unique`): if r < s then
-- (r+1)^k ≤ s^k ≤ n < (r+1)^k. `root` computes it by bisection on a bracket
-- lo^k ≤ n < hi^k, starting from lo = 0, hi = n + 1. Each step tests the
-- midpoint lo + ⌈(hi − lo − 1)/2⌉ and keeps the half that still brackets
-- n, so the gap hi − lo shrinks to 1 after about log₂(n + 1) steps; the
-- recursion is well founded on the gap. The result carries its
-- certificate, and by uniqueness agrees with any other root computation.
-- Constructive counterpart of the primitive recursive `Nat.nthRoot` used in
--   OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/ABC/Effective/PrimitiveRecursion.lean,
--   `primrec_nthRoot` (there: computability; here: a certified algorithm).
module Arithmetic.IntegerRoot where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; _∸_; z≤n; s≤s; ⌊_/2⌋)
open import Data.Nat.Properties
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; acc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

-- r is the integer k-th root of n.
Root : ℕ → ℕ → ℕ → Set
Root k n r = r ^ k ≤ n × n < suc r ^ k

unique : ∀ {k n r s} → Root k n r → Root k n s → r ≡ s
unique {k} {n} {r} {s} (r-low , r-high) (s-low , s-high) with <-cmp r s
... | tri≈ _ e _ = e
... | tri< r<s _ _ = ⊥-elim (<-irrefl refl (<-≤-trans r-high (≤-trans (^-monoˡ-≤ k r<s) s-low)))
... | tri> _ _ s<r = ⊥-elim (<-irrefl refl (<-≤-trans s-high (≤-trans (^-monoˡ-≤ k s<r) r-low)))

private
  half≤ : ∀ e → ⌊ e /2⌋ ≤ e
  half≤ zero = z≤n
  half≤ (suc zero) = z≤n
  half≤ (suc (suc e)) = s≤s (m≤n⇒m≤1+n (half≤ e))

  -- lo + (2 + e) = (lo + (1 + h)) + (1 + (e ∸ h)) for h ≤ e.
  regroup : ∀ lo e h → h ≤ e → lo + suc (suc e) ≡ (lo + suc h) + suc (e ∸ h)
  regroup lo e h h≤e = trans (cong (λ t → lo + suc (suc t)) (sym (m+[n∸m]≡n h≤e)))
    (trans (cong (lo +_) (cong suc (sym (+-suc h (e ∸ h))))) (sym (+-assoc lo (suc h) (suc (e ∸ h)))))

  -- Bisection on the bracket lo^k ≤ n < (lo + suc g)^k.
  bisect : ∀ k n lo g → Acc _<_ g → lo ^ k ≤ n → n < (lo + suc g) ^ k → Σ ℕ (Root k n)
  bisect k n lo zero _ low high = lo , low , subst (λ t → n < t ^ k) (+-comm lo 1) high
  bisect k n lo (suc e) (acc rec) low high with (lo + suc h) ^ k ≤? n
    where h = ⌊ e /2⌋
  ... | yes mid-low = bisect k n (lo + suc h) (e ∸ h) (rec (s≤s (m∸n≤m e h))) mid-low
          (subst (λ t → n < t ^ k) (regroup lo e h (half≤ e)) high)
    where h = ⌊ e /2⌋
  ... | no mid-high = bisect k n lo h (rec (s≤s (half≤ e))) low (≰⇒> mid-high)
    where h = ⌊ e /2⌋

  -- n < (n + 1)^k for k ≥ 1.
  below-power : ∀ n k → n < suc n ^ suc k
  below-power n k = <-≤-trans (n<1+n n) (m≤m*n (suc n) (suc n ^ k) {{m^n≢0 (suc n) k}})

root : ∀ k n → Σ ℕ (Root (suc k) n)
root k n = bisect (suc k) n 0 n (<-wellFounded n) z≤n (below-power n k)
