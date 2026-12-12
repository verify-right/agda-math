{-# OPTIONS --safe --without-K #-}
-- Min-plus (tropical) matrix products over ℕ.
--
-- For n × n matrices with entries in ℕ (n ≥ 1, written Fin (suc n)),
--   (A ⊗ B)(i, j) = min_k A(i, k) + B(k, j)                       (`_⊗_`).
-- The product is associative (`⊗-assoc`): + distributes over min on both
-- sides (`min-+ˡ`, `min-+ʳ`), and minima over two indices commute
-- (`min-swap`). Read as path weights, (A ⊗ B)(i, j) is the least weight
-- of a two-step walk i → k → j, so iterated products give shortest walks
-- of fixed length (the basis of min-plus APSP algorithms).
-- Reference: R. Williams, "Faster all-pairs shortest paths via circuit
-- complexity", SIAM J. Comput. 47 (2018) (min-plus products and APSP);
-- Lean counterpart: anthropics/formal-math, 3sum-apsp,
-- `agreement_minPlusProduct`.
module Algebra.MinPlus where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊓_)
open import Data.Nat.Properties using (+-distribˡ-⊓; +-distribʳ-⊓; ⊓-assoc; ⊓-comm; +-assoc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Relation.Binary.PropositionalEquality

-- min_{i ≤ n} f(i).
min : ∀ {n} → (Fin (suc n) → ℕ) → ℕ
min {zero} f = f F.zero
min {suc n} f = f F.zero ⊓ min (λ i → f (F.suc i))

min-cong : ∀ {n} {f g : Fin (suc n) → ℕ} → (∀ i → f i ≡ g i) → min f ≡ min g
min-cong {zero} e = e F.zero
min-cong {suc n} e = cong₂ _⊓_ (e F.zero) (min-cong (λ i → e (F.suc i)))

min-+ˡ : ∀ {n} a (f : Fin (suc n) → ℕ) → a + min f ≡ min (λ i → a + f i)
min-+ˡ {zero} a f = refl
min-+ˡ {suc n} a f = trans (+-distribˡ-⊓ a (f F.zero) _) (cong ((a + f F.zero) ⊓_) (min-+ˡ a (λ i → f (F.suc i))))

min-+ʳ : ∀ {n} a (f : Fin (suc n) → ℕ) → min f + a ≡ min (λ i → f i + a)
min-+ʳ {zero} a f = refl
min-+ʳ {suc n} a f = trans (+-distribʳ-⊓ a (f F.zero) _) (cong ((f F.zero + a) ⊓_) (min-+ʳ a (λ i → f (F.suc i))))

private
  -- (a ⊓ b) ⊓ (c ⊓ d) = (a ⊓ c) ⊓ (b ⊓ d).
  shuffle : ∀ a b c d → (a ⊓ b) ⊓ (c ⊓ d) ≡ (a ⊓ c) ⊓ (b ⊓ d)
  shuffle a b c d = trans (⊓-assoc a b (c ⊓ d)) (trans (cong (a ⊓_) (trans (sym (⊓-assoc b c d)) (trans (cong (_⊓ d) (⊓-comm b c)) (⊓-assoc c b d))))
    (sym (⊓-assoc a c (b ⊓ d))))

min-⊓ : ∀ {n} (f g : Fin (suc n) → ℕ) → min (λ i → f i ⊓ g i) ≡ min f ⊓ min g
min-⊓ {zero} f g = refl
min-⊓ {suc n} f g = trans (cong ((f F.zero ⊓ g F.zero) ⊓_) (min-⊓ (λ i → f (F.suc i)) (λ i → g (F.suc i))))
  (shuffle (f F.zero) (g F.zero) _ _)

min-swap : ∀ {m n} (f : Fin (suc m) → Fin (suc n) → ℕ) → min (λ i → min (f i)) ≡ min (λ j → min (λ i → f i j))
min-swap {zero} f = refl
min-swap {suc m} f = trans (cong (min (f F.zero) ⊓_) (min-swap (λ i → f (F.suc i)))) (sym (min-⊓ (λ j → f F.zero j) (λ j → min (λ i → f (F.suc i) j))))

Matrix : ℕ → Set
Matrix n = Fin (suc n) → Fin (suc n) → ℕ

_⊗_ : ∀ {n} → Matrix n → Matrix n → Matrix n
(A ⊗ B) i j = min (λ k → A i k + B k j)

⊗-assoc : ∀ {n} (A B C : Matrix n) i j → ((A ⊗ B) ⊗ C) i j ≡ (A ⊗ (B ⊗ C)) i j
⊗-assoc A B C i j = begin
  min (λ l → min (λ k → A i k + B k l) + C l j)
    ≡⟨ min-cong (λ l → min-+ʳ (C l j) (λ k → A i k + B k l)) ⟩
  min (λ l → min (λ k → A i k + B k l + C l j))
    ≡⟨ min-swap (λ l k → A i k + B k l + C l j) ⟩
  min (λ k → min (λ l → A i k + B k l + C l j))
    ≡⟨ min-cong (λ k → trans (min-cong (λ l → +-assoc (A i k) (B k l) (C l j))) (sym (min-+ˡ (A i k) (λ l → B k l + C l j)))) ⟩
  min (λ k → A i k + min (λ l → B k l + C l j)) ∎
  where open ≡-Reasoning

private
  -- A 2-vertex example: edge weights 0→1 = 3, 1→0 = 1, loops 0.
  W : Matrix 1
  W F.zero F.zero = 0
  W F.zero (F.suc F.zero) = 3
  W (F.suc F.zero) F.zero = 1
  W (F.suc F.zero) (F.suc F.zero) = 0

  _ : (W ⊗ W) (F.suc F.zero) (F.suc F.zero) ≡ 0
  _ = refl
  _ : (W ⊗ W) F.zero (F.suc F.zero) ≡ 3
  _ = refl
