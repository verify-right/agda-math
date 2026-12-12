{-# OPTIONS --safe --without-K #-}
-- Min-plus (tropical) matrix products over ℕ.
--
-- For n × n matrices with entries in ℕ (n ≥ 1, written Fin (suc n)),
--   (A ⊗ B)(i, j) = min_k A(i, k) + B(k, j)                       (`_⊗_`).
-- The product is associative (`⊗-assoc`): + distributes over min on both
-- sides (`min-+ˡ`, `min-+ʳ`), and minima over two indices commute
-- (`min-swap`). Read as path weights, (A ⊗ B)(i, j) is the least weight
-- of a two-step walk i → k → j, and iterated products give shortest walks
-- of fixed length (`power-walks`), the basis of min-plus APSP algorithms.
-- Reference: R. Williams, "Faster all-pairs shortest paths via circuit
-- complexity", SIAM J. Comput. 47 (2018) (min-plus products and APSP);
-- Lean counterpart: anthropics/formal-math, 3sum-apsp,
-- `agreement_minPlusProduct`.
module Algebra.MinPlus where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _⊓_)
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

------------------------------------------------------------------------
-- Powers are shortest walks of fixed length:
--   A^(k+1)(i, j) = min over v ∈ V^k of A(i, v₁) + A(v₁, v₂) + ⋯ + A(v_k, j)   (`power-walks`).

open import Data.Vec.Base using (Vec; []; _∷_)

-- A^(k+1), by A^(k+2) = A ⊗ A^(k+1).
power : ∀ {n} → Matrix n → ℕ → Matrix n
power A zero = A
power A (suc k) = A ⊗ power A k

-- Weight of the walk i → v₁ → ⋯ → v_k → j.
weight : ∀ {n k} → Matrix n → Fin (suc n) → Vec (Fin (suc n)) k → Fin (suc n) → ℕ
weight A i [] j = A i j
weight A i (a ∷ v) j = A i a + weight A a v j

-- Minimum over all intermediate-vertex sequences of length k.
minV : ∀ {n} k → (Vec (Fin (suc n)) k → ℕ) → ℕ
minV zero f = f []
minV (suc k) f = min (λ a → minV k (λ v → f (a ∷ v)))

private
  minV-cong : ∀ {n} k {f g : Vec (Fin (suc n)) k → ℕ} → (∀ v → f v ≡ g v) → minV k f ≡ minV k g
  minV-cong zero e = e []
  minV-cong (suc k) e = min-cong (λ a → minV-cong k (λ v → e (a ∷ v)))

  minV-+ˡ : ∀ {n} k c (f : Vec (Fin (suc n)) k → ℕ) → c + minV k f ≡ minV k (λ v → c + f v)
  minV-+ˡ zero c f = refl
  minV-+ˡ (suc k) c f = trans (min-+ˡ c (λ a → minV k (λ v → f (a ∷ v)))) (min-cong (λ a → minV-+ˡ k c (λ v → f (a ∷ v))))

power-walks : ∀ {n} (A : Matrix n) k i j → power A k i j ≡ minV k (λ v → weight A i v j)
power-walks A zero i j = refl
power-walks A (suc k) i j = min-cong (λ a → trans (cong (A i a +_) (power-walks A k a j)) (minV-+ˡ k (A i a) (λ v → weight A a v j)))

-- The minimum is below every entry (`min-≤`). With zero-weight loops
-- (A(i, i) = 0) longer walks are never heavier: A^(k+2) ≤ A^(k+1)
-- (`power-mono`), since a walk may pause at its start.
open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (m⊓n≤m; m⊓n≤n; ≤-trans; ≤-refl; ≤-reflexive)

min-≤ : ∀ {n} (f : Fin (suc n) → ℕ) i → min f ≤ f i
min-≤ {zero} f F.zero = ≤-refl
min-≤ {suc n} f F.zero = m⊓n≤m (f F.zero) _
min-≤ {suc n} f (F.suc i) = ≤-trans (m⊓n≤n (f F.zero) _) (min-≤ (λ k → f (F.suc k)) i)

power-mono : ∀ {n} (A : Matrix n) → (∀ i → A i i ≡ 0) → ∀ k i j → power A (suc k) i j ≤ power A k i j
power-mono A loops k i j = ≤-trans (min-≤ (λ a → A i a + power A k a j) i) (≤-reflexive (cong (_+ power A k i j) (loops i)))

-- Powers compose: A^(a+b+2) = A^(a+1) ⊗ A^(b+1) (`power-+`), so shortest
-- walks of length 2ᵏ can be computed by k min-plus squarings.
power-+ : ∀ {n} (A : Matrix n) a b i j → power A (suc (a ℕ.+ b)) i j ≡ (power A a ⊗ power A b) i j
power-+ A zero b i j = refl
power-+ A (suc a) b i j = trans (min-cong (λ k → cong (A i k ℕ.+_) (power-+ A a b k j))) (sym (⊗-assoc A (power A a) (power A b) i j))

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
