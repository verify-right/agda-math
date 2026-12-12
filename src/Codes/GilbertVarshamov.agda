{-# OPTIONS --safe --without-K #-}
-- The Gilbert–Varshamov bound for binary codes, with the greedy code.
--
-- Scan all words of length n and keep a word when it is at distance at
-- least e + 1 from every word kept so far (`greedy`). The result
--   * has pairwise distance at least e + 1 (`greedy-far`);
--   * covers 𝔽₂ⁿ by balls of radius e (`greedy-covers`),
-- so 2ⁿ ≤ M · vol n e (`gilbert-varshamov`). The scan and the counting are
-- the instance Close = (distance ≤ e) of `Codes.GreedyPacking`; vol is from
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
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does; Dec)
import Codes.GreedyPacking as GreedyPacking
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

-- [d ≤? t] agrees with `within d t`.
within-dec : ∀ d t → (if does (d ≤? t) then 1 else 0) ≡ within d t
within-dec d t = by-decision (d ≤? t)
  where
  outside : ∀ d t → ¬ d ≤ t → within d t ≡ 0
  outside zero t ¬le = ⊥-elim (¬le z≤n)
  outside (suc d) zero _ = refl
  outside (suc d) (suc t) ¬le = outside d t (λ le → ¬le (s≤s le))
  by-decision : (x : Dec (d ≤ t)) → (if does x then 1 else 0) ≡ within d t
  by-decision (yes le) = sym (within-complete le)
  by-decision (no ¬le) = sym (outside d t ¬le)

module _ (e : ℕ) {n : ℕ} where

  private
    module G = GreedyPacking {A = Word n} (λ c y → dist c y ≤ e) (λ c y → dist c y ≤? e)
      (λ {c} → subst (_≤ e) (sym (dist-self c)) z≤n) (λ {c} {y} p → subst (_≤ e) (dist-comm c y) p)

  code : List (Word n)
  code = G.code (words n)

  gilbert-varshamov : AllPairs (Far (suc e)) code × 2 ^ n ≤ length code * vol n e
  gilbert-varshamov = AllPairs.map (λ apart → ≰⇒> apart) (G.code-separated (words n)) ,
    subst (_≤ length code * vol n e) (length-words n)
      (G.packing-bound (words n) (vol n e) (λ c → ≤-reflexive (trans (Σ-cong (words n) (λ y → within-dec (dist c y) e)) (ball-volume c e))))
