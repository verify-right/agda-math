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
-- remaining rounds; it equals the direct count over all sᵏ sequences
-- (`failures-count`). Typical use: sumcheck, where a cheating prover's round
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

------------------------------------------------------------------------
-- `failures` is the number of challenge sequences that meet a bad round.

open import Data.List.Base using (_++_; map; concatMap)
open import Data.Bool.Base using (_∨_)

-- All length-k sequences over S.
sequences : ℕ → List (List A)
sequences zero = [] ∷ []
sequences (suc k) = concatMap (λ r → map (r ∷_) (sequences k)) S

-- Does the sequence meet a bad challenge (prefix-dependent)?
hits : (List A → A → Bool) → List A → Bool
hits bad [] = false
hits bad (r ∷ rs) = bad [] r ∨ hits (λ pre → bad (r ∷ pre)) rs

countL : ∀ {B : Set a} → (B → Bool) → List B → ℕ
countL p [] = 0
countL p (x ∷ xs) = (if p x then 1 else 0) + countL p xs

private
  countL-++ : ∀ {B : Set a} (p : B → Bool) xs ys → countL p (xs ++ ys) ≡ countL p xs + countL p ys
  countL-++ p [] ys = refl
  countL-++ p (x ∷ xs) ys = trans (cong ((if p x then 1 else 0) +_) (countL-++ p xs ys)) (sym (+-assoc (if p x then 1 else 0) (countL p xs) (countL p ys)))

  countL-map : ∀ {B C : Set a} (p : C → Bool) (f : B → C) xs → countL p (map f xs) ≡ countL (λ x → p (f x)) xs
  countL-map p f [] = refl
  countL-map p f (x ∷ xs) = cong ((if p (f x) then 1 else 0) +_) (countL-map p f xs)

  countL-true : ∀ {B : Set a} (xs : List B) → countL (λ _ → true) xs ≡ length xs
  countL-true [] = refl
  countL-true (x ∷ xs) = cong suc (countL-true xs)

  length-sequences : ∀ k → length (sequences k) ≡ s ^ k
  length-sequences zero = refl
  length-sequences (suc k) = trans (go S) refl
    where
    go : ∀ xs → length (concatMap (λ r → map (r ∷_) (sequences k)) xs) ≡ length xs * s ^ k
    go [] = refl
    go (x ∷ xs) = trans (Data.List.Properties.length-++ (map (x ∷_) (sequences k)))
      (cong₂ _+_ (trans (Data.List.Properties.length-map (x ∷_) (sequences k)) (length-sequences k)) (go xs))
      where import Data.List.Properties

  -- One branch: a bad first challenge counts every continuation.
  branch : ∀ k (bad : List A → A → Bool) (r : A) → countL (λ t → bad [] r ∨ hits (λ pre → bad (r ∷ pre)) t) (sequences k)
                     ≡ (if bad [] r then s ^ k else countL (hits (λ pre → bad (r ∷ pre))) (sequences k))
  branch k bad r with bad [] r
  ... | true = trans (countL-true (sequences k)) (length-sequences k)
  ... | false = refl

failures-count : ∀ k (bad : List A → A → Bool) → countL (hits bad) (sequences k) ≡ failures k bad
failures-count zero bad = refl
failures-count (suc k) bad = go S
  where
  go : ∀ xs → countL (hits bad) (concatMap (λ r → map (r ∷_) (sequences k)) xs)
            ≡ ΣL xs (λ r → if bad [] r then s ^ k else failures k (λ pre → bad (r ∷ pre)))
  go [] = refl
  go (x ∷ xs) = trans (countL-++ (hits bad) (map (x ∷_) (sequences k)) _)
    (cong₂ _+_ (trans (countL-map (hits bad) (x ∷_) (sequences k))
                 (trans (branch k bad x) (lift (bad [] x))))
               (go xs))
    where
    lift : ∀ b → (if b then s ^ k else countL (hits (λ pre → bad (x ∷ pre))) (sequences k))
               ≡ (if b then s ^ k else failures k (λ pre → bad (x ∷ pre)))
    lift true = refl
    lift false = failures-count k (λ pre → bad (x ∷ pre))
