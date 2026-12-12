{-# OPTIONS --safe --without-K #-}
-- Kummer's theorem: for p prime, the p-adic valuation of C(m + n, m) is the
-- number of carries when adding m and n in base p.
--
-- Adding with incoming carry c ∈ {0, 1}, the next carry is
-- c′ = [m mod p + n mod p + c ≥ p] (`carry`), and
--   ⌊(m + n + c)/p⌋ = ⌊m/p⌋ + ⌊n/p⌋ + c′                         (`step`).
-- Iterating through Legendre's sum L(k) = Σ_{i ≥ 1} ⌊k/pⁱ⌋ gives
--   L(m + n + c) = L(m) + L(n) + carries(m, n, c)                (`legendre-carries`),
-- and with `NumberTheory.BinomialValuation.binomial-valuation`
--   v_p(C(m + n, m)) = carries(m, n, 0)                          (`kummer`).
-- Reference: E. E. Kummer, Über die Ergänzungssätze zu den allgemeinen
-- Reciprocitätsgesetzen, J. reine angew. Math. 44 (1852), 93–146, p. 116.
open import Data.Nat.Base using (ℕ)
module NumberTheory.Kummer (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n; +-distrib-/; m*n/n≡m; m*n%n≡0; m<n⇒m/n≡0; m%n≡m∸m/n*n)
open import Data.Nat.Primality using (Prime)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import NumberTheory.Legendre q using (p; L; legendre)
open import NumberTheory.Valuation q using (valuation)
open import Combinatorics.SubsetRank using (C)
open import NumberTheory.BinomialValuation q using (binomial-valuation; C-nonzero)

private
  instance
    p-nonzero : NonZero p
    p-nonzero = _

  -- (r + k·p)/p = k for r < p.
  div-lemma : ∀ r k → r < p → (r + k * p) / p ≡ k
  div-lemma r k r<p = trans (+-distrib-/ r (k * p) bound)
    (trans (cong₂ _+_ (m<n⇒m/n≡0 r<p) (m*n/n≡m k p)) refl)
    where
    bound : r % p + (k * p) % p < p
    bound = subst (_< p) (sym (trans (cong₂ _+_ (trans (m%n≡m∸m/n*n r p) (cong (λ z → r ∸ z * p) (m<n⇒m/n≡0 r<p))) (m*n%n≡0 k p)) (+-identityʳ r))) r<p

  split : ∀ m → m ≡ m % p + m / p * p
  split m = m≡m%n+[m/n]*n m p

  eq1 : ∀ r s c a b p → (r + a * p) + (s + b * p) + c ≡ (r + s + c) + (a + b) * p
  eq1 = solve-∀
  eq2 : ∀ t a b p → (p + t) + (a + b) * p ≡ t + (a + b + 1) * p
  eq2 = solve-∀

-- 0 if the digit sum stays below p, else 1.
over : ∀ {r} → Dec (r < p) → ℕ
over (yes _) = 0
over (no _) = 1

carry : ℕ → ℕ → ℕ → ℕ
carry m n c = over (m % p + n % p + c <? p)

private
 step′ : ∀ m n c → c ≤ 1 → (d : Dec (m % p + n % p + c < p)) → (m + n + c) / p ≡ m / p + n / p + over d
 step′ m n c c≤1 (yes r<p) = trans (cong (_/ p) whole) (trans (div-lemma _ _ r<p) (sym (+-identityʳ _)))
  where
  whole : m + n + c ≡ (m % p + n % p + c) + (m / p + n / p) * p
  whole = trans (cong₂ (λ x y → x + y + c) (split m) (split n)) (eq1 (m % p) (n % p) c (m / p) (n / p) p)
 step′ m n c c≤1 (no r≮p) = trans (cong (_/ p) whole) (div-lemma t _ t<p)
  where
  r = m % p + n % p + c
  p≤r : p ≤ r
  p≤r = ≮⇒≥ r≮p
  t = r ∸ p
  pt : p + t ≡ r
  pt = m+[n∸m]≡n p≤r
  whole : m + n + c ≡ t + (m / p + n / p + 1) * p
  whole = trans (cong₂ (λ x y → x + y + c) (split m) (split n))
    (trans (eq1 (m % p) (n % p) c (m / p) (n / p) p)
      (trans (cong (_+ (m / p + n / p) * p) (sym pt)) (eq2 t (m / p) (n / p) p)))
  t<p : t < p
  t<p = +-cancelˡ-< p t p (subst (_< p + p) (sym pt) r<2p)
    where
    sc≤p : n % p + c ≤ p
    sc≤p = ≤-trans (+-monoʳ-≤ (n % p) c≤1) (subst (_≤ p) (+-comm 1 (n % p)) (m%n<n n p))
    r<2p : r < p + p
    r<2p = subst (_< p + p) (sym (+-assoc (m % p) (n % p) c)) (+-mono-<-≤ (m%n<n m p) sc≤p)

step : ∀ m n c → c ≤ 1 → (m + n + c) / p ≡ m / p + n / p + carry m n c
step m n c c≤1 = step′ m n c c≤1 (m % p + n % p + c <? p)

-- Carries when adding m and n in base p with incoming carry c, over f digits.
carries : ℕ → ℕ → ℕ → ℕ → ℕ
carries zero m n c = 0
carries (suc f) m n c = carry m n c + carries f (m / p) (n / p) (carry m n c)

private
  carry≤1 : ∀ m n c → carry m n c ≤ 1
  carry≤1 m n c = o (m % p + n % p + c <? p)
    where
    o : ∀ {r} (d : Dec (r < p)) → over d ≤ 1
    o (yes _) = z≤n
    o (no _) = ≤-refl

legendre-carries : ∀ f m n c → c ≤ 1 → L f (m + n + c) ≡ L f m + L f n + carries f m n c
legendre-carries zero m n c _ = refl
legendre-carries (suc f) m n c c≤1 = begin
  (m + n + c) / p + L f ((m + n + c) / p)
    ≡⟨ cong (λ t → t + L f t) (step m n c c≤1) ⟩
  (a + b + k) + L f (a + b + k)
    ≡⟨ cong ((a + b + k) +_) (legendre-carries f a b k (carry≤1 m n c)) ⟩
  (a + b + k) + (L f a + L f b + carries f a b k)
    ≡⟨ arrange a b k (L f a) (L f b) (carries f a b k) ⟩
  (a + L f a) + (b + L f b) + (k + carries f a b k) ∎
  where
  open ≡-Reasoning
  a = m / p
  b = n / p
  k = carry m n c
  arrange : ∀ a b k x y z → (a + b + k) + (x + y + z) ≡ (a + x) + (b + y) + (k + z)
  arrange = solve-∀

private
  shrink : ∀ {n f} → n ≤ suc f → n / p ≤ f
  shrink {zero} _ = z≤n
  shrink {suc n} {f} h = ≤-pred (≤-trans (m/n<m (suc n) p (s≤s (s≤s z≤n))) h)
    where open import Data.Nat.DivMod using (m/n<m)

  -- Extra fuel does not change L.
  L-stable : ∀ f n → n ≤ f → L (suc f) n ≡ L f n
  L-stable zero zero _ = refl
  L-stable (suc f) n h = cong (n / p +_) (L-stable f (n / p) (shrink h))

  L-extend : ∀ n d → L (n + d) n ≡ legendre n
  L-extend n zero = cong (λ f → L f n) (+-identityʳ n)
  L-extend n (suc d) = trans (cong (λ f → L f n) (+-suc n d))
    (trans (L-stable (n + d) n (m≤m+n n d)) (L-extend n d))

kummer : Prime p → ∀ m n → valuation (C (m + n) m) {{C-nonzero m n}} ≡ carries (m + n) m n 0
kummer pp m n = +-cancelʳ-≡ (legendre m + legendre n) _ _ (begin
  valuation (C (m + n) m) {{C-nonzero m n}} + (legendre m + legendre n)
    ≡⟨ binomial-valuation pp m n ⟩
  legendre (m + n)
    ≡⟨ cong (L (m + n)) (sym (+-identityʳ (m + n))) ⟩
  L (m + n) (m + n + 0)
    ≡⟨ legendre-carries (m + n) m n 0 z≤n ⟩
  L (m + n) m + L (m + n) n + carries (m + n) m n 0
    ≡⟨ cong₂ (λ a b → a + b + carries (m + n) m n 0) (L-extend m n) (trans (cong (λ f → L f n) (+-comm m n)) (L-extend n m)) ⟩
  legendre m + legendre n + carries (m + n) m n 0
    ≡⟨ +-comm (legendre m + legendre n) _ ⟩
  carries (m + n) m n 0 + (legendre m + legendre n) ∎)
  where open ≡-Reasoning
