{-# OPTIONS --safe --without-K #-}
-- The Hamming (sphere-packing) bound for binary codes.
--
-- The Hamming ball of radius t around any word of length n has
-- vol n t words (`ball-volume`), where
--   vol 0 t = 1,   vol (n + 1) t = vol n t + vol n (t − 1)   (vol n (−1) = 0),
-- that is, vol n t = Σ_{i ≤ t} C(n, i) (`vol-binomial`). If distinct positions of a code C
-- are at distance at least d and 2t < d, the balls of radius t around
-- codewords are disjoint, so |C| · vol n t ≤ 2ⁿ (`hamming-bound`).
-- Proof: count pairs (y, c) with dist c y ≤ t in two orders over the
-- enumeration `words n` of 𝔽₂ⁿ.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/ClassicalBounds/DistanceBounds.lean,
--   `InformationTheory.CodingBounds.hamming_spherePacking_bound`
--   (binary alphabet; radius any t with 2t < d).
-- Reference: R. W. Hamming, "Error detecting and error correcting codes",
-- Bell System Tech. J. 29 (1950), 147–160; MacWilliams–Sloane, Ch. 1 §5,
-- Theorem 6.
module Codes.HammingBound where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.List.Properties using (map-++; length-++; length-map)
open import Data.Nat.ListAction using (sum)
open import Data.Nat.ListAction.Properties using (sum-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Combinatorics.SubsetRank using (C)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Codes.Plotkin using (Word; ind; dist; Far; Σ; Σ-cong; Σ-+; Σ-map; Σ-zero)
open import Codes.UniqueDecoding using (balls-disjoint)

-- All words of length n.
words : ∀ n → List (Word n)
words zero = [] ∷ []
words (suc n) = map (false ∷_) (words n) ++ map (true ∷_) (words n)

length-words : ∀ n → length (words n) ≡ 2 ^ n
length-words zero = refl
length-words (suc n) = begin
  length (map (false ∷_) (words n) ++ map (true ∷_) (words n))
    ≡⟨ length-++ (map (false ∷_) (words n)) ⟩
  length (map (false ∷_) (words n)) + length (map (true ∷_) (words n))
    ≡⟨ cong₂ _+_ (trans (length-map _ (words n)) (length-words n)) (trans (length-map _ (words n)) (length-words n)) ⟩
  2 ^ n + 2 ^ n
    ≡⟨ cong (2 ^ n +_) (sym (+-identityʳ (2 ^ n))) ⟩
  2 ^ suc n  ∎
  where open ≡-Reasoning

Σ-++ : ∀ {a} {A : Set a} (C D : List A) f → Σ (C ++ D) f ≡ Σ C f + Σ D f
Σ-++ C D f = trans (cong sum (map-++ f C D)) (sum-++ (map f C) (map f D))

-- Sum over 𝔽₂ⁿ⁺¹ splits by the first bit.
Σ-words : ∀ n f → Σ (words (suc n)) f ≡ Σ (words n) (λ y → f (false ∷ y)) + Σ (words n) (λ y → f (true ∷ y))
Σ-words n f = trans (Σ-++ (map (false ∷_) (words n)) _ f) (cong₂ _+_ (Σ-map (words n) _ f) (Σ-map (words n) _ f))

Σ-swap : ∀ {a b} {A : Set a} {B : Set b} (C : List A) (D : List B) (f : A → B → ℕ) →
  Σ C (λ x → Σ D (f x)) ≡ Σ D (λ y → Σ C (λ x → f x y))
Σ-swap [] D f = sym (Σ-zero D)
Σ-swap (x ∷ C) D f = trans (cong (Σ D (f x) +_) (Σ-swap C D f)) (sym (Σ-+ D (f x) _))

Σ-const : ∀ {a} {A : Set a} (C : List A) k → Σ C (λ _ → k) ≡ length C * k
Σ-const [] k = refl
Σ-const (x ∷ C) k = cong (k +_) (Σ-const C k)

Σ-mono : ∀ {a} {A : Set a} (C : List A) {f g : A → ℕ} → (∀ x → f x ≤ g x) → Σ C f ≤ Σ C g
Σ-mono [] le = z≤n
Σ-mono (x ∷ C) le = +-mono-≤ (le x) (Σ-mono C le)

------------------------------------------------------------------------
-- Ball volume

-- 1 if d ≤ t, else 0.
within : ℕ → ℕ → ℕ
within zero t = 1
within (suc d) zero = 0
within (suc d) (suc t) = within d t

within-≤1 : ∀ d t → within d t ≤ 1
within-≤1 zero t = ≤-refl
within-≤1 (suc d) zero = z≤n
within-≤1 (suc d) (suc t) = within-≤1 d t

within-sound : ∀ d t → within d t ≡ 1 → d ≤ t
within-sound zero t _ = z≤n
within-sound (suc d) (suc t) e = s≤s (within-sound d t e)

vol : ℕ → ℕ → ℕ
vol zero t = 1
vol (suc n) zero = vol n zero
vol (suc n) (suc t) = vol n (suc t) + vol n t

ball : ∀ {n} → Word n → ℕ → ℕ
ball {n} c t = Σ (words n) (λ y → within (dist c y) t)

ball-volume : ∀ {n} (c : Word n) t → ball c t ≡ vol n t
ball-volume [] t = refl
ball-volume {suc n} (a ∷ c) t = trans (Σ-words n (λ y → within (dist (a ∷ c) y) t)) (go a t)
  where
  below : ℕ → ℕ
  below zero = 0
  below (suc t) = vol n t
  shifted : ∀ t → Σ (words n) (λ y → within (suc (dist c y)) t) ≡ below t
  shifted zero = Σ-zero (words n)
  shifted (suc t) = ball-volume c t
  go : ∀ a t → Σ (words n) (λ y → within (ind (a xor false) + dist c y) t)
             + Σ (words n) (λ y → within (ind (a xor true) + dist c y) t) ≡ vol (suc n) t
  go false zero = trans (cong₂ _+_ (ball-volume c zero) (shifted zero)) (+-identityʳ _)
  go false (suc t) = cong₂ _+_ (ball-volume c (suc t)) (shifted (suc t))
  go true zero = trans (cong₂ _+_ (shifted zero) (ball-volume c zero)) refl
  go true (suc t) = trans (cong₂ _+_ (shifted (suc t)) (ball-volume c (suc t))) (+-comm (vol n t) _)

-- Σ_{i ≤ t} C(n, i).
binomials : ℕ → ℕ → ℕ
binomials n zero = C n zero
binomials n (suc t) = binomials n t + C n (suc t)

binomials-zero : ∀ t → binomials zero t ≡ 1
binomials-zero zero = refl
binomials-zero (suc t) = trans (+-identityʳ _) (binomials-zero t)

binomials-pascal : ∀ n t → binomials (suc n) (suc t) ≡ binomials n (suc t) + binomials n t
binomials-pascal n zero = arith (C n 1)
  where
  arith : ∀ a → 1 + (1 + a) ≡ (1 + a) + 1
  arith = solve-∀
binomials-pascal n (suc t) rewrite binomials-pascal n t =
  arith (binomials n t) (C n (suc t)) (C n (suc (suc t)))
  where
  arith : ∀ s a b → ((s + a) + s) + (a + b) ≡ ((s + a) + b) + (s + a)
  arith = solve-∀

vol-binomial : ∀ n t → vol n t ≡ binomials n t
vol-binomial zero t = sym (binomials-zero t)
vol-binomial (suc n) zero = vol-binomial n zero
vol-binomial (suc n) (suc t) = trans (cong₂ _+_ (vol-binomial n (suc t)) (vol-binomial n t)) (sym (binomials-pascal n t))

------------------------------------------------------------------------
-- The bound

private
  -- A word lies in at most one ball.
  at-most-one : ∀ {n d t} {C : List (Word n)} → AllPairs (Far d) C → 2 * t < d →
    ∀ y → Σ C (λ c → within (dist c y) t) ≤ 1
  at-most-one [] small y = z≤n
  at-most-one {n} {d} {t} {c ∷ C} (far ∷ rest) small y with within (dist c y) t in e
  ... | zero = at-most-one rest small y
  ... | suc zero = ≤-reflexive (cong suc (others C far))
    where
    others : ∀ C → All (Far d c) C → Σ C (λ c′ → within (dist c′ y) t) ≡ 0
    others [] [] = refl
    others (c′ ∷ C) (p ∷ ps) with within (dist c′ y) t in e′
    ... | zero = others C ps
    ... | suc zero = ⊥-elim (balls-disjoint {t = t} {c₁ = c} {c₂ = c′} p small y (within-sound _ _ e) (within-sound _ _ e′))
    ... | suc (suc k) = ⊥-elim (<⇒≱ (s≤s (s≤s z≤n)) (subst (_≤ 1) e′ (within-≤1 (dist c′ y) t)))
  ... | suc (suc k) = ⊥-elim (<⇒≱ (s≤s (s≤s z≤n)) (subst (_≤ 1) e (within-≤1 (dist c y) t)))

hamming-bound : ∀ {n d t} {C : List (Word n)} → AllPairs (Far d) C → 2 * t < d →
  length C * vol n t ≤ 2 ^ n
hamming-bound {n} {d} {t} {C} far small = begin
  length C * vol n t                                         ≡⟨ sym (Σ-const C (vol n t)) ⟩
  Σ C (λ _ → vol n t)                                        ≡⟨ sym (Σ-cong C (λ c → ball-volume c t)) ⟩
  Σ C (λ c → Σ (words n) (λ y → within (dist c y) t))       ≡⟨ Σ-swap C (words n) _ ⟩
  Σ (words n) (λ y → Σ C (λ c → within (dist c y) t))       ≤⟨ Σ-mono (words n) (at-most-one far small) ⟩
  Σ (words n) (λ _ → 1)                                      ≡⟨ Σ-const (words n) 1 ⟩
  length (words n) * 1                                       ≡⟨ *-identityʳ _ ⟩
  length (words n)                                           ≡⟨ length-words n ⟩
  2 ^ n  ∎
  where open ≤-Reasoning
