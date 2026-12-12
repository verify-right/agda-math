------------------------------------------------------------------------
-- The handshake lemma
--
-- A multigraph on vertices Fin n is a list of edges (u, w) (loops and
-- repeated edges allowed).  The degree of v counts the edge endpoints
-- equal to v, so a loop counts twice.  Then
--
--   Σ_v deg v = 2 · |E|                                  (`handshake`),
--
-- because each edge contributes one to the degree of each endpoint:
-- Σ_v [u = v] = 1 (`point-sum`).  Consequently the number of odd-degree
-- vertices is even.
--
-- Reference: L. Euler, "Solutio problematis ad geometriam situs
-- pertinentis", 1736; R. Diestel, "Graph Theory", 5th ed., §1.2,
-- Proposition 1.2.1.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Graph.Handshake where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; _+_; _*_) renaming (zero to zero′; suc to suc′)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable.Core using (does; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

Edge : ℕ → Set
Edge n = Fin n × Fin n

-- Σ over vertices.
Σ : ∀ {n} → (Fin n → ℕ) → ℕ
Σ {zero′} f = 0
Σ {suc′ n} f = f zero + Σ (λ i → f (suc i))

Σ-ext : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → Σ f ≡ Σ g
Σ-ext {zero′}  e = refl
Σ-ext {suc′ n} e = cong₂ _+_ (e zero) (Σ-ext (λ i → e (suc i)))

Σ-+ : ∀ {n} (f g : Fin n → ℕ) → Σ (λ i → f i + g i) ≡ Σ f + Σ g
Σ-+ {zero′}  f g = refl
Σ-+ {suc′ n} f g =
  trans (cong (f zero + g zero +_) (Σ-+ (λ i → f (suc i)) (λ i → g (suc i))))
        (law (f zero) (g zero) (Σ (λ i → f (suc i))) (Σ (λ i → g (suc i))))
  where
  law : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
  law = solve-∀

Σ-zero : ∀ n → Σ {n} (λ _ → 0) ≡ 0
Σ-zero zero′    = refl
Σ-zero (suc′ n) = Σ-zero n

indicator : ∀ {n} → Fin n → Fin n → ℕ
indicator u v = if does (u ≟ v) then 1 else 0

-- Exactly one vertex equals u.
point-sum : ∀ {n} (u : Fin n) → Σ (indicator u) ≡ 1
point-sum {suc′ n} zero    = cong (1 +_) (Σ-zero n)
point-sum {suc′ n} (suc u) = point-sum u

degree : ∀ {n} → List (Edge n) → Fin n → ℕ
degree []             v = 0
degree ((u , w) ∷ es) v = indicator u v + indicator w v + degree es v

handshake : ∀ {n} (es : List (Edge n)) → Σ (degree es) ≡ 2 * length es
handshake {n} [] = Σ-zero n
handshake ((u , w) ∷ es) = begin
  Σ (λ v → indicator u v + indicator w v + degree es v)
    ≡⟨ Σ-+ (λ v → indicator u v + indicator w v) (degree es) ⟩
  Σ (λ v → indicator u v + indicator w v) + Σ (degree es)
    ≡⟨ cong₂ _+_ (trans (Σ-+ (indicator u) (indicator w)) (cong₂ _+_ (point-sum u) (point-sum w)))
                 (handshake es) ⟩
  2 + 2 * length es
    ≡⟨ law (length es) ⟩
  2 * Data.List.Base.length ((u , w) ∷ es) ∎
  where
  open ≡-Reasoning
  law : ∀ k → 2 + 2 * k ≡ 2 * (1 + k)
  law = solve-∀
