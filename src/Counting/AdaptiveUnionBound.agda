{-# OPTIONS --safe --without-K #-}
-- An adaptive union bound for interactive protocols.
--
-- Challenges r₁, …, r_k are drawn from a list S of s elements. In round i
-- the set of bad challenges may depend on the earlier ones: bad pre r says
-- whether r is bad after the prefix pre. If every round has at most d bad
-- challenges, whatever the prefix, then the number of challenge sequences
-- that meet a bad challenge in some round is at most k·d·s^(k−1):
--   failures (suc m) bad ≤ (suc m)·d·sᵐ                      (`union-bound`).
-- `failures` counts the sequences by their first bad round: a bad first
-- challenge spoils all s^(k−1) continuations, a good one passes to the
-- remaining rounds. Typical use: sumcheck, where a cheating prover's round
-- polynomial differs from the true one and agrees with it on at most d
-- challenges (`Codes.ReedSolomonDistance.agreement-bound`), so the
-- soundness error is at most k·d/s.
-- Reference: C. Lund, L. Fortnow, H. Karloff, N. Nisan, "Algebraic methods
-- for interactive proof systems", J. ACM 39 (1992), 859–868; J. Thaler,
-- Proofs, Arguments, and Zero-Knowledge (2022), §4.1 (sumcheck soundness).
open import Data.List.Base using (List)
module Counting.AdaptiveUnionBound {a} {A : Set a} (S : List A) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)

s : ℕ
s = length S

ΣL : List A → (A → ℕ) → ℕ
ΣL [] f = 0
ΣL (x ∷ xs) f = f x + ΣL xs f

Σ : (A → ℕ) → ℕ
Σ = ΣL S

-- Number of bad challenges in one round.
count : (A → Bool) → ℕ
count b = Σ (λ r → if b r then 1 else 0)

-- Number of length-k challenge sequences that meet a bad challenge.
failures : ℕ → (List A → A → Bool) → ℕ
failures zero bad = 0
failures (suc k) bad = Σ (λ r → if bad [] r then s ^ k else failures k (λ pre → bad (r ∷ pre)))

private
  Σ-mono : ∀ {f g : A → ℕ} → (∀ r → f r ≤ g r) → Σ f ≤ Σ g
  Σ-mono {f} {g} le = go S
    where
    go : ∀ xs → ΣL xs f ≤ ΣL xs g
    go [] = z≤n
    go (x ∷ xs) = +-mono-≤ (le x) (go xs)

  Σ-+ : ∀ (f g : A → ℕ) → Σ (λ r → f r + g r) ≡ Σ f + Σ g
  Σ-+ f g = go S
    where
    go : ∀ xs → ΣL xs (λ r → f r + g r) ≡ ΣL xs f + ΣL xs g
    go [] = refl
    go (x ∷ xs) = trans (cong (f x + g x +_) (go xs)) (shuffle (f x) (g x) _ _)
      where
      shuffle : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
      shuffle = solve-∀

  Σ-*ʳ : ∀ (f : A → ℕ) c → Σ (λ r → f r * c) ≡ Σ f * c
  Σ-*ʳ f c = go S
    where
    go : ∀ xs → ΣL xs (λ r → f r * c) ≡ ΣL xs f * c
    go [] = refl
    go (x ∷ xs) = trans (cong (f x * c +_) (go xs)) (sym (*-distribʳ-+ c (f x) _))

  Σ-const : ∀ c → Σ (λ _ → c) ≡ s * c
  Σ-const c = go S
    where
    go : ∀ xs → ΣL xs (λ _ → c) ≡ length xs * c
    go [] = refl
    go (x ∷ xs) = cong (c +_) (go xs)

  -- if b then X else Y ≤ [b]·X + Y.
  split : ∀ (b : Bool) X Y → (if b then X else Y) ≤ (if b then 1 else 0) * X + Y
  split true X Y = ≤-trans (≤-reflexive (sym (+-identityʳ X))) (+-mono-≤ (≤-reflexive (sym (*-identityˡ X))) z≤n)
  split false X Y = ≤-refl

union-bound : ∀ d (bad : List A → A → Bool) → (∀ pre → count (bad pre) ≤ d) →
  ∀ m → failures (suc m) bad ≤ suc m * d * s ^ m
union-bound d bad small zero = ≤-trans (small []) (≤-reflexive (sym (trans (*-identityʳ _) (+-identityʳ d))))
union-bound d bad small (suc m) = begin
  Σ (λ r → if bad [] r then s ^ suc m else failures (suc m) (λ pre → bad (r ∷ pre)))
    ≤⟨ Σ-mono (λ r → ≤-trans (split (bad [] r) _ _)
         (+-monoʳ-≤ ((if bad [] r then 1 else 0) * s ^ suc m) (union-bound d (λ pre → bad (r ∷ pre)) (λ pre → small (r ∷ pre)) m))) ⟩
  Σ (λ r → (if bad [] r then 1 else 0) * s ^ suc m + suc m * d * s ^ m)
    ≡⟨ trans (Σ-+ _ _) (cong₂ _+_ (Σ-*ʳ (λ r → if bad [] r then 1 else 0) (s ^ suc m)) (Σ-const (suc m * d * s ^ m))) ⟩
  count (bad []) * s ^ suc m + s * (suc m * d * s ^ m)
    ≤⟨ +-monoˡ-≤ (s * (suc m * d * s ^ m)) (*-monoˡ-≤ (s ^ suc m) (small [])) ⟩
  d * s ^ suc m + s * (suc m * d * s ^ m)
    ≡⟨ arith d s m (s ^ m) ⟩
  suc (suc m) * d * s ^ suc m ∎
  where
  open ≤-Reasoning
  arith : ∀ d s m t → d * (s * t) + s * (suc m * d * t) ≡ suc (suc m) * d * (s * t)
  arith = solve-∀
