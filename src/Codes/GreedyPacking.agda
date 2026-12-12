{-# OPTIONS --safe --without-K #-}
-- Greedy packings in a finite universe (generic Gilbert argument).
--
-- Fix a list U (the universe) and a decidable relation Close that is
-- reflexive and symmetric. Scanning U and keeping each word that is not
-- close to any word kept so far (`greedy`) gives a list `code` that
--   * has no two close words (`code-separated`);
--   * is close to every word of U (`code-covers`);
-- so if every ball {y ∈ U : Close c y} has at most V words,
--   |U| ≤ |code| · V                                        (`packing-bound`).
-- Only balls around codewords need the bound V, and codewords lie in U
-- (`code-⊆`), so V may use properties of the words of U.
-- `Codes.GilbertVarshamov` is the instance U = 𝔽₂ⁿ, Close = distance ≤ e.
-- Related: agda-coding-theory `Coding.GilbertConstruction` and
-- `Coding.GeneralizedGilbert` build linear codes for translation-invariant
-- error sets; the scan here is non-linear and needs no group structure.
-- Reference: E. N. Gilbert, "A comparison of signalling alphabets", Bell
-- System Tech. J. 31 (1952), 504–522.
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Decidable; Reflexive; Symmetric)
open import Data.List.Base using (List)
module Codes.GreedyPacking {a ℓ} {A : Set a} (Close : Rel A ℓ) (close? : Decidable Close)
  (refl-close : Reflexive Close) (sym-close : Symmetric Close) where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using ([]; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_; all?)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤n+m; +-mono-≤; *-identityʳ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
import Data.Sum.Base as Sum
open import Function.Base using (_∘_; id)
open import Relation.Nullary using (yes; no; ¬_; does)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality
open import Codes.Plotkin using (Σ)
open import Codes.HammingBound using (Σ-swap; Σ-const; Σ-mono)

Apart : A → A → Set ℓ
Apart c y = ¬ Close c y

Covered : List A → A → Set _
Covered C y = ∃ λ c → c ∈ C × Close c y

greedy : List A → List A → List A
greedy [] acc = acc
greedy (y ∷ ys) acc with all? (λ c → ¬? (close? c y)) acc
... | yes _ = greedy ys (y ∷ acc)
... | no _ = greedy ys acc

private
  flip-all : ∀ {y} {acc : List A} → All (λ c → Apart c y) acc → All (Apart y) acc
  flip-all [] = []
  flip-all (p ∷ ps) = (λ c → p (sym-close c)) ∷ flip-all ps

  near : ∀ (acc : List A) {y} → ¬ All (λ c → Apart c y) acc → Covered acc y
  near [] ¬all = ⊥-elim (¬all [])
  near (c ∷ acc) {y} ¬all with close? c y
  ... | yes p = c , here refl , p
  ... | no ¬p = let (c′ , m , q) = near acc (λ ps → ¬all (¬p ∷ ps)) in c′ , there m , q

greedy-separated : ∀ ys acc → AllPairs Apart acc → AllPairs Apart (greedy ys acc)
greedy-separated [] acc ok = ok
greedy-separated (y ∷ ys) acc ok with all? (λ c → ¬? (close? c y)) acc
... | yes p = greedy-separated ys (y ∷ acc) (flip-all p ∷ ok)
... | no _ = greedy-separated ys acc ok

greedy-⊇ : ∀ ys acc {c} → c ∈ acc → c ∈ greedy ys acc
greedy-⊇ [] acc m = m
greedy-⊇ (y ∷ ys) acc m with all? (λ c → ¬? (close? c y)) acc
... | yes _ = greedy-⊇ ys (y ∷ acc) (there m)
... | no _ = greedy-⊇ ys acc m

greedy-covers : ∀ ys acc {y} → y ∈ ys → Covered (greedy ys acc) y
greedy-covers (z ∷ zs) acc (here refl) with all? (λ c → ¬? (close? c z)) acc
... | yes _ = z , greedy-⊇ zs (z ∷ acc) (here refl) , refl-close
... | no ¬all = let (c , m , q) = near acc ¬all in c , greedy-⊇ zs acc m , q
greedy-covers (z ∷ zs) acc (there m) with all? (λ c → ¬? (close? c z)) acc
... | yes _ = greedy-covers zs (z ∷ acc) m
... | no _ = greedy-covers zs acc m

-- Every kept word was in the accumulator or in the scanned list.
greedy-⊆ : ∀ ys acc {c} → c ∈ greedy ys acc → c ∈ acc ⊎ c ∈ ys
greedy-⊆ [] acc m = inj₁ m
greedy-⊆ (y ∷ ys) acc m with all? (λ c → ¬? (close? c y)) acc
... | yes _ = [ [ (λ eq → inj₂ (here eq)) , inj₁ ]′ ∘ split , inj₂ ∘ there ]′ (greedy-⊆ ys (y ∷ acc) m)
  where
  split : ∀ {c} → c ∈ y ∷ acc → c ≡ y ⊎ c ∈ acc
  split (here p) = inj₁ p
  split (there p) = inj₂ p
... | no _ = Sum.map₂ there (greedy-⊆ ys acc m)

module _ (U : List A) where

  code : List A
  code = greedy U []

  code-separated : AllPairs Apart code
  code-separated = greedy-separated U [] []

  code-covers : ∀ {y} → y ∈ U → Covered code y
  code-covers = greedy-covers U []

  code-⊆ : ∀ {c} → c ∈ code → c ∈ U
  code-⊆ m = [ (λ ()) , id ]′ (greedy-⊆ U [] m)

  -- [Close c y] ∈ {0, 1}.
  indicator : A → A → ℕ
  indicator c y = if does (close? c y) then 1 else 0

  -- The ball of c inside U.
  ball : A → ℕ
  ball c = Σ U (indicator c)

  private
    member : ∀ {C : List A} {c y} → c ∈ C → Close c y → 1 ≤ Σ C (λ c′ → indicator c′ y)
    member {c′ ∷ C} {y = y} (here refl) p with close? c′ y
    ... | yes _ = s≤s z≤n
    ... | no ¬p = ⊥-elim (¬p p)
    member {c′ ∷ C} (there m) p = ≤-trans (member m p) (m≤n+m _ _)

    Σ-mono-∈ : ∀ (D : List A) {f g : A → ℕ} → (∀ {y} → y ∈ D → f y ≤ g y) → Σ D f ≤ Σ D g
    Σ-mono-∈ [] le = z≤n
    Σ-mono-∈ (x ∷ D) le = +-mono-≤ (le (here refl)) (Σ-mono-∈ D (λ m → le (there m)))

  packing-bound : ∀ V → (∀ {c} → c ∈ code → ball c ≤ V) → length U ≤ length code * V
  packing-bound V small = begin
    length U                                        ≡⟨ sym (*-identityʳ _) ⟩
    length U * 1                                    ≡⟨ sym (Σ-const U 1) ⟩
    Σ U (λ _ → 1)                                   ≤⟨ Σ-mono-∈ U (λ m → let (c , c∈ , p) = code-covers m in member c∈ p) ⟩
    Σ U (λ y → Σ code (λ c → indicator c y))        ≡⟨ sym (Σ-swap code U (λ c y → indicator c y)) ⟩
    Σ code ball                                     ≤⟨ Σ-mono-∈ code small ⟩
    Σ code (λ _ → V)                                ≡⟨ Σ-const code V ⟩
    length code * V ∎
    where open ℕP.≤-Reasoning
