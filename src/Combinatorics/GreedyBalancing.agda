------------------------------------------------------------------------
-- Greedy load balancing (list scheduling)
--
-- Items of sizes w₁, w₂, … are placed one by one into the currently
-- least-loaded of N bins.  If every item has size ≤ B, every bin ends
-- with load ≤ (total)/N + B, stated without division as
--
--   N · load i ≤ total + N · B                            (`balanced`),
--
-- and the loads sum to the total (`conserved`).  Invariant: the least
-- loaded bin has N · load ≤ total (minimum ≤ average), and adding an
-- item of size ≤ B to it keeps N · load ≤ total + N · B.
--
-- References: R. L. Graham, "Bounds for certain multiprocessing
-- anomalies", Bell System Technical Journal 45(9), 1966, 1563–1581,
-- doi:10.1002/j.1538-7305.1966.tb01709.x (list scheduling).
-- Formalization: lean-liquid (rev ee479587)
-- `combinatorial_lemma.exists_partition` (src/combinatorial_lemma/
-- partition.lean), the same greedy argument for summable sequences in
-- ℝ≥0 with B = 1, used for Lemma 9.8 of Scholze's "Lectures on
-- condensed mathematics".  This module is the finite, exact-arithmetic
-- version, with the assignment computed.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Combinatorics.GreedyBalancing where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.ListAction using (sum)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _≤ᵇ_; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (if_then_else_; true; false)
import Data.Bool.Base
import Data.Empty
import Relation.Nullary.Negation.Core
import Relation.Nullary.Decidable.Core
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (yes; no; does)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

Loads : ℕ → Set
Loads n = Fin n → ℕ

total : ∀ {n} → Loads n → ℕ
total {zero}  f = 0
total {suc n} f = f zero + total (λ i → f (suc i))

-- A least-loaded bin.
argmin : ∀ {n} → Loads (suc n) → Fin (suc n)
argmin {zero}  f = zero
argmin {suc n} f with f zero ≤ᵇ f (suc (argmin (λ i → f (suc i))))
... | true  = zero
... | false = suc (argmin (λ i → f (suc i)))

argmin-least : ∀ {n} (f : Loads (suc n)) i → f (argmin f) ≤ f i
argmin-least {zero}  f zero = ℕP.≤-refl
argmin-least {suc n} f i with f zero ≤ᵇ f (suc (argmin (λ i → f (suc i)))) in eq
argmin-least {suc n} f zero    | true  = ℕP.≤-refl
argmin-least {suc n} f (suc i) | true  =
  ℕP.≤-trans (ℕP.≤ᵇ⇒≤ _ _ (subst Data.Bool.Base.T (sym eq) _))
             (argmin-least (λ i → f (suc i)) i)
argmin-least {suc n} f zero    | false =
  ℕP.<⇒≤ (ℕP.≰⇒> (λ le → bad (ℕP.≤⇒≤ᵇ le)))
  where
  bad : Data.Bool.Base.T (f zero ≤ᵇ f (suc (argmin (λ i → f (suc i))))) → Data.Empty.⊥
  bad t = subst Data.Bool.Base.T eq t
argmin-least {suc n} f (suc i) | false = argmin-least (λ i → f (suc i)) i

-- Minimum ≤ average.
min-average : ∀ {n} (f : Loads n) c → (∀ i → c ≤ f i) → n * c ≤ total f
min-average {zero}  f c _  = z≤n
min-average {suc n} f c le = ℕP.+-mono-≤ (le zero) (min-average (λ i → f (suc i)) c (λ i → le (suc i)))

-- Add w to bin j.
add : ∀ {n} → Fin n → ℕ → Loads n → Loads n
add j w f i = if does (i ≟ j) then f i + w else f i

total-add : ∀ {n} (j : Fin n) w f → total (add j w f) ≡ total f + w
total-add {suc n} zero w f = trans (cong (λ t → f zero + w + t) (unchanged n f))
                                   (law (f zero) w (total (λ i → f (suc i))))
  where
  law : ∀ a w t → a + w + t ≡ a + t + w
  law = solve-∀
  unchanged : ∀ n (f : Loads (suc n)) →
              total {n} (λ i → add zero w f (suc i)) ≡ total (λ i → f (suc i))
  unchanged n f = refl
total-add {suc n} (suc j) w f =
  trans (cong (f zero +_) (trans (cong total (shift j)) (total-add j w (λ i → f (suc i)))))
        (sym (ℕP.+-assoc (f zero) _ w))
  where
  shift : ∀ j → (λ i → add (suc j) w f (suc i)) ≡ add j w (λ i → f (suc i))
  shift j = refl

add-here : ∀ {n} (j : Fin n) w f → add j w f j ≡ f j + w
add-here j w f with j ≟ j
... | yes _ = refl
... | no ¬p = Data.Empty.⊥-elim (¬p refl)

------------------------------------------------------------------------
-- The greedy assignment

place : ∀ {n} → List ℕ → Loads (suc n) → Loads (suc n)
place []       f = f
place (w ∷ ws) f = place ws (add (argmin f) w f)

greedy : ∀ n → List ℕ → Loads (suc n)
greedy n ws = place ws (λ _ → 0)

conserved-from : ∀ {n} ws (f : Loads (suc n)) → total (place ws f) ≡ total f + sum ws
conserved-from []       f = sym (ℕP.+-identityʳ (total f))
conserved-from (w ∷ ws) f =
  trans (conserved-from ws (add (argmin f) w f))
    (trans (cong (_+ sum ws) (total-add (argmin f) w f)) (ℕP.+-assoc (total f) w (sum ws)))

-- Invariant: N · f i ≤ total f + N · B for every bin.
Balanced : ∀ {n} → ℕ → Loads (suc n) → Set
Balanced {n} B f = ∀ i → suc n * f i ≤ total f + suc n * B

add-other : ∀ {n} (j : Fin n) w f i → Relation.Nullary.Negation.Core.¬ (i ≡ j) →
            add j w f i ≡ f i
add-other j w f i ne with i ≟ j
... | yes e = Data.Empty.⊥-elim (ne e)
... | no _  = refl

private
  -- Adding w ≤ B to a least-loaded bin j keeps the invariant.
  step′ : ∀ {n} B w (f : Loads (suc n)) j → (∀ i → f j ≤ f i) → w ≤ B →
          Balanced B f → Balanced B (add j w f)
  step′ {n} B w f j least w≤B bal i = cases (i ≟ j)
    where
    open ℕP.≤-Reasoning
    grow : total f + suc n * B ≤ total (add j w f) + suc n * B
    grow = begin
      total f + suc n * B        ≤⟨ ℕP.+-monoˡ-≤ (suc n * B) (ℕP.m≤m+n (total f) w) ⟩
      total f + w + suc n * B    ≡⟨ cong (_+ suc n * B) (sym (total-add j w f)) ⟩
      total (add j w f) + suc n * B ∎
    cases : Relation.Nullary.Decidable.Core.Dec (i ≡ j) →
            suc n * add j w f i ≤ total (add j w f) + suc n * B
    cases (yes refl) = begin
      suc n * add i w f i        ≡⟨ cong (suc n *_) (add-here i w f) ⟩
      suc n * (f i + w)          ≡⟨ ℕP.*-distribˡ-+ (suc n) (f i) w ⟩
      suc n * f i + suc n * w    ≤⟨ ℕP.+-mono-≤ (min-average f (f i) least)
                                                (ℕP.*-monoʳ-≤ (suc n) w≤B) ⟩
      total f + suc n * B        ≤⟨ grow ⟩
      total (add i w f) + suc n * B ∎
    cases (no ne) = begin
      suc n * add j w f i        ≡⟨ cong (suc n *_) (add-other j w f i ne) ⟩
      suc n * f i                ≤⟨ bal i ⟩
      total f + suc n * B        ≤⟨ grow ⟩
      total (add j w f) + suc n * B ∎

  step : ∀ {n} B w (f : Loads (suc n)) → w ≤ B → Balanced B f →
         Balanced B (add (argmin f) w f)
  step B w f = step′ B w f (argmin f) (argmin-least f)

balanced-from : ∀ {n} B ws (f : Loads (suc n)) → All (_≤ B) ws → Balanced B f →
                Balanced B (place ws f)
balanced-from B []       f []          bal = bal
balanced-from B (w ∷ ws) f (w≤B ∷ ok) bal =
  balanced-from B ws (add (argmin f) w f) ok (step B w f w≤B bal)

-- Main theorem.
conserved : ∀ n ws → total (greedy n ws) ≡ sum ws
conserved n ws = trans (conserved-from ws (λ _ → 0)) (zero-total n)
  where
  zero-total : ∀ n → total {suc n} (λ _ → 0) + sum ws ≡ sum ws
  zero-total n = cong (_+ sum ws) (zeros (suc n))
    where
    zeros : ∀ m → total {m} (λ _ → 0) ≡ 0
    zeros zero = refl
    zeros (suc m) = zeros m

balanced : ∀ n B ws → All (_≤ B) ws →
           ∀ i → suc n * greedy n ws i ≤ sum ws + suc n * B
balanced n B ws ok i = subst (λ t → suc n * greedy n ws i ≤ t + suc n * B)
  (conserved n ws)
  (balanced-from B ws (λ _ → 0) ok start i)
  where
  start : Balanced B (λ _ → 0)
  start i = subst (_≤ total {suc n} (λ _ → 0) + suc n * B) (sym (ℕP.*-zeroʳ (suc n))) z≤n
