{-# OPTIONS --safe --without-K #-}
-- The Gilbert–Varshamov bound for binary codes, with the greedy code.
--
-- Scan all words of length n and keep a word when it is at distance at
-- least e + 1 from every word kept so far (`greedy`). The result
--   * has pairwise distance at least e + 1 (`greedy-far`);
--   * covers 𝔽₂ⁿ by balls of radius e (`greedy-covers`),
-- so 2ⁿ ≤ M · vol n e (`gilbert-varshamov`), with vol from
-- `Codes.HammingBound`.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/ClassicalBounds/DistanceBounds.lean,
--   `InformationTheory.CodingBounds.gilbert_varshamov_bound`, via
--   TauCeti `TauCeti.exists_code_gilbert_bound` (binary alphabet; the code
--   is computed rather than shown to exist; the source's extra conclusion
--   2 ≤ |C| under vol < 2ⁿ is not ported).
-- Reference: E. N. Gilbert, "A comparison of signalling alphabets", Bell
-- System Tech. J. 31 (1952), 504–522; MacWilliams–Sloane, Ch. 1 §5, Theorem 12.
module Codes.GilbertVarshamov where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_; all?)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Empty using (⊥-elim)
open import Codes.Plotkin using (Word; dist; dist-comm; dist-self; Far; Σ; Σ-cong)
open import Codes.HammingBound

-- Some word of C is within distance e of y.
Covered : ∀ {n} → ℕ → List (Word n) → Word n → Set
Covered e C y = ∃ λ c → c ∈ C × dist c y ≤ e

within-complete : ∀ {d t} → d ≤ t → within d t ≡ 1
within-complete {zero} _ = refl
within-complete {suc d} {suc t} (s≤s le) = within-complete le

Σ-member : ∀ {a} {A : Set a} {C : List A} {c} (f : A → ℕ) → c ∈ C → f c ≤ Σ C f
Σ-member {C = x ∷ C} f (here refl) = m≤m+n (f x) _
Σ-member {C = x ∷ C} f (there m) = ≤-trans (Σ-member f m) (m≤n+m _ (f x))

module _ (e : ℕ) {n : ℕ} where

  far? : (acc : List (Word n)) (y : Word n) → _
  far? acc y = all? (λ c → suc e ≤? dist c y) acc

  greedy : List (Word n) → List (Word n) → List (Word n)
  greedy [] acc = acc
  greedy (y ∷ ys) acc with far? acc y
  ... | yes _ = greedy ys (y ∷ acc)
  ... | no _ = greedy ys acc

  private
    flip-all : ∀ {y} {acc : List (Word n)} → All (λ c → suc e ≤ dist c y) acc → All (Far (suc e) y) acc
    flip-all [] = []
    flip-all {y} (_∷_ {c} p ps) = subst (suc e ≤_) (dist-comm c y) p ∷ flip-all ps

    near : ∀ (acc : List (Word n)) {y} → ¬ All (λ c → suc e ≤ dist c y) acc → Covered e acc y
    near [] ¬all = ⊥-elim (¬all [])
    near (c ∷ acc) {y} ¬all with suc e ≤? dist c y
    ... | yes p = let (c′ , m , le) = near acc (λ ps → ¬all (p ∷ ps)) in c′ , there m , le
    ... | no ¬p = c , here refl , ≤-pred (≰⇒> ¬p)

  greedy-far : ∀ ys acc → AllPairs (Far (suc e)) acc → AllPairs (Far (suc e)) (greedy ys acc)
  greedy-far [] acc ok = ok
  greedy-far (y ∷ ys) acc ok with far? acc y
  ... | yes p = greedy-far ys (y ∷ acc) (flip-all p ∷ ok)
  ... | no _ = greedy-far ys acc ok

  -- Kept words stay kept.
  greedy-⊇ : ∀ ys acc {c} → c ∈ acc → c ∈ greedy ys acc
  greedy-⊇ [] acc m = m
  greedy-⊇ (y ∷ ys) acc m with far? acc y
  ... | yes _ = greedy-⊇ ys (y ∷ acc) (there m)
  ... | no _ = greedy-⊇ ys acc m

  greedy-covers : ∀ ys acc {y} → y ∈ ys → Covered e (greedy ys acc) y
  greedy-covers (z ∷ zs) acc (here refl) with far? acc z
  ... | yes _ = z , greedy-⊇ zs (z ∷ acc) (here refl) , subst (_≤ e) (sym (dist-self z)) z≤n
  ... | no ¬all = let (c , m , le) = near acc ¬all in c , greedy-⊇ zs acc m , le
  greedy-covers (z ∷ zs) acc (there m) with far? acc z
  ... | yes _ = greedy-covers zs (z ∷ acc) m
  ... | no _ = greedy-covers zs acc m

  code : List (Word n)
  code = greedy (words n) []

  gilbert-varshamov : AllPairs (Far (suc e)) code × 2 ^ n ≤ length code * vol n e
  gilbert-varshamov = greedy-far (words n) [] [] , (begin
    2 ^ n                                                    ≡⟨ sym (length-words n) ⟩
    length (words n)                                         ≡⟨ sym (*-identityʳ _) ⟩
    length (words n) * 1                                     ≡⟨ sym (Σ-const (words n) 1) ⟩
    Σ (words n) (λ _ → 1)                                    ≤⟨ Σ-mono-∈ (words n) cover ⟩
    Σ (words n) (λ y → Σ code (λ c → within (dist c y) e))   ≡⟨ sym (Σ-swap code (words n) _) ⟩
    Σ code (λ c → ball c e)                                  ≡⟨ Σ-cong code (λ c → ball-volume c e) ⟩
    Σ code (λ _ → vol n e)                                   ≡⟨ Σ-const code (vol n e) ⟩
    length code * vol n e  ∎)
    where
    open ≤-Reasoning
    cover : ∀ {y} → y ∈ words n → 1 ≤ Σ code (λ c → within (dist c y) e)
    cover {y} m with greedy-covers (words n) [] m
    ... | c , c∈ , le = subst (_≤ _) (within-complete le) (Σ-member (λ c → within (dist c y) e) c∈)
    Σ-mono-∈ : ∀ (D : List (Word n)) {f g : Word n → ℕ} → (∀ {y} → y ∈ D → f y ≤ g y) → Σ D f ≤ Σ D g
    Σ-mono-∈ [] le = z≤n
    Σ-mono-∈ (x ∷ D) le = +-mono-≤ (le (here refl)) (Σ-mono-∈ D (λ m → le (there m)))
