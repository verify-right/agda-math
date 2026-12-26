{-# OPTIONS --safe --without-K #-}
-- Pairs of subsets with a given union.
--
-- For U ⊆ {1..k}, the pairs (S, T) of subsets with S ∪ T = U number
-- 3^|U| (`union-count`): each element of U lies in S only, in T only or
-- in both, and each element outside U lies in neither. In the Λ² sieve
-- the coefficient of the moment m(U) is Σ_{S∪T=U} λ_S λ_T, so with
-- |λ_S| ≤ 1 it is at most 3^|U| in absolute value.
-- Background: H. Halberstam, H.-E. Richert, Sieve Methods, Academic Press,
--   1974, Chapter 3 (Selberg's upper bound method, p. 97), where the Λ²
--   error term is controlled by such counts. The identity itself is the
--   elementary count of 3 choices per element of U, stated for subsets.
module Sieve.UnionCount where

open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Properties using (+-0-commutativeMonoid; +-identityʳ; +-assoc; +-comm)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Algebra.WordSum as WordSum using (IsWordSum)
open import Relation.Binary.PropositionalEquality

Bits : ℕ → Set
Bits = Vec Bool

Σ : ∀ {k} → (Bits k → ℕ) → ℕ
Σ {zero} f = f []
Σ {suc k} f = Σ (λ S → f (false ∷ S)) + Σ (λ S → f (true ∷ S))

private
  words : IsWordSum (setoid ℕ) [] _∷_ (λ _ f → f false + f true) (λ k → Σ {k})
  words = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

  module W = WordSum.PairLaws +-0-commutativeMonoid (λ _ → false) (λ _ → true) words

Σ-cong : ∀ {k} {f g : Bits k → ℕ} → (∀ S → f S ≡ g S) → Σ f ≡ Σ g
Σ-cong = W.cong _

Σ-zero : ∀ {k} → Σ {k} (λ _ → 0) ≡ 0
Σ-zero {k} = W.vanishes k (λ _ → refl)

Σ-+ : ∀ {k} (f g : Bits k → ℕ) → Σ (λ S → f S + g S) ≡ Σ f + Σ g
Σ-+ = W.∙-homo _

_∪_ : ∀ {k} → Bits k → Bits k → Bits k
_∪_ = zipWith _∨_

-- [S ≡ T] as 0 or 1.
same : ∀ {k} → Bits k → Bits k → ℕ
same [] [] = 1
same (false ∷ S) (false ∷ T) = same S T
same (true ∷ S) (true ∷ T) = same S T
same (false ∷ S) (true ∷ T) = 0
same (true ∷ S) (false ∷ T) = 0

size : ∀ {k} → Bits k → ℕ
size [] = 0
size (u ∷ U) = (if u then 1 else 0) + size U

pairs : ∀ {k} → Bits k → ℕ
pairs U = Σ (λ S → Σ (λ T → same (S ∪ T) U))

union-count : ∀ {k} (U : Bits k) → pairs U ≡ 3 ^ size U
union-count [] = refl
union-count {suc k} (false ∷ U) = begin
  Σ {k} (λ S → Σ (λ T → same (S ∪ T) U) + Σ {k} (λ T → 0)) + Σ {k} (λ S → Σ {k} (λ T → 0) + Σ {k} (λ T → 0))
    ≡⟨ cong₂ _+_ (Σ-cong (λ S → trans (cong (Σ (λ T → same (S ∪ T) U) +_) (Σ-zero {k})) (+-identityʳ _)))
                 (trans (Σ-cong {k} (λ S → cong₂ _+_ (Σ-zero {k}) (Σ-zero {k}))) (Σ-zero {k})) ⟩
  pairs U + 0
    ≡⟨ +-identityʳ _ ⟩
  pairs U
    ≡⟨ union-count U ⟩
  3 ^ size U ∎
  where open ≡-Reasoning
union-count {suc k} (true ∷ U) = begin
  Σ {k} (λ S → Σ {k} (λ T → 0) + Σ (λ T → same (S ∪ T) U)) + Σ {k} (λ S → Σ (λ T → same (S ∪ T) U) + Σ (λ T → same (S ∪ T) U))
    ≡⟨ cong₂ _+_ (Σ-cong (λ S → cong (_+ Σ (λ T → same (S ∪ T) U)) (Σ-zero {k}))) (Σ-+ (λ S → Σ (λ T → same (S ∪ T) U)) _) ⟩
  pairs U + (pairs U + pairs U)
    ≡⟨ cong (λ P → P + (P + P)) (union-count U) ⟩
  n + (n + n)
    ≡⟨ cong (λ t → n + (n + t)) (sym (+-identityʳ n)) ⟩
  3 ^ suc (size U) ∎
  where
  open ≡-Reasoning
  n = 3 ^ size U
