{-# OPTIONS --safe --without-K #-}
-- Stern's diatomic sequence and the Calkin–Wilf tree.
--
-- Stern's sequence fusc is determined by fusc 0 = 0, fusc 1 = 1,
-- fusc (2n) = fusc n and fusc (2n + 1) = fusc n + fusc (n + 1)
-- (`fusc-even`, `fusc-odd`). We compute it by structural recursion on
-- binary numerals, carrying the window (fusc n, fusc (n+1), fusc (n+2)).
-- Results:
--   * the Calkin–Wilf node at the path whose bits are read as the binary
--     number n ≥ 1 (least significant bit = last step) is
--     (fusc n, fusc (n + 1)) (`node-fusc`);
--   * fusc (2ʳ - 1) = r and fusc (2ʳ) = 1 (`fusc-mersenne`, `fusc-power`),
--     from the right spine of the tree;
--   * hence consecutive values fusc n, fusc (n + 1) at such n are coprime
--     (`fusc-coprime`), and every pair of positive coprime integers occurs
--     as (fusc n, fusc (n + 1)) (`fusc-onto-coprime`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/NumberTheory/ContinuedFractions/SternDiatomic/CalkinWilf.lean,
--   `calkinWilf_two_mul_add_one`, `calkinWilf_two_mul_add_two`
--   (constructive counterpart on pairs instead of rationals: `node-fusc`);
--   PaperLib/NumberTheory/ContinuedFractions/SternDiatomic/CoprimePairs.lean,
--   `fusc_two_pow_sub_one` (direct port: `fusc-mersenne`),
--   `existsUnique_fusc_coprime_pair` (existence part: `fusc-onto-coprime`;
--   uniqueness follows from `Rational.CalkinWilf.node-injective` for
--   indices given by paths).
-- References: M. A. Stern, "Über eine zahlentheoretische Funktion",
-- J. Reine Angew. Math. 55 (1858), 193–220; N. Calkin, H. S. Wilf,
-- "Recounting the rationals", Amer. Math. Monthly 107 (2000), 360–363;
-- E. W. Dijkstra, EWD 570 (fusc).
module Rational.SternDiatomic where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_; _∸_)
open import Data.Nat.Binary.Base as B using (ℕᵇ; 2[1+_]; 1+[2_]; toℕ; fromℕ)
open import Data.Nat.Binary.Properties as BP using (toℕ-fromℕ; toℕ-injective; toℕ-suc)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Properties using (+-suc; +-identityʳ; +-comm)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
open import Rational.CalkinWilf using (Pair; node; node-coprime; path; node-path)

-- The window (fusc n, fusc (n + 1), fusc (n + 2)).
record Window : Set where
  constructor ⟨_,_,_⟩
  field f₀ f₁ f₂ : ℕ
open Window

window : ℕᵇ → Window
window B.zero = ⟨ 0 , 1 , 1 ⟩
window 1+[2 x ] with window x
... | ⟨ a , b , c ⟩ = ⟨ a + b , b , b + c ⟩
window 2[1+ x ] with window x
... | ⟨ a , b , c ⟩ = ⟨ b , b + c , c ⟩

fusc : ℕ → ℕ
fusc n = f₀ (window (fromℕ n))

-- Moving to the successor shifts the window.
window-suc : ∀ x → f₀ (window (B.suc x)) ≡ f₁ (window x) × f₁ (window (B.suc x)) ≡ f₂ (window x)
window-suc B.zero = refl , refl
window-suc 1+[2 x ] with window x
... | ⟨ a , b , c ⟩ = refl , refl
window-suc 2[1+ x ] with window x | window (B.suc x) | window-suc x
... | ⟨ a , b , c ⟩ | ⟨ a′ , b′ , c′ ⟩ | e₀ , e₁ = cong₂ _+_ e₀ e₁ , e₁

private
  fromℕ-suc : ∀ n → fromℕ (suc n) ≡ B.suc (fromℕ n)
  fromℕ-suc n = toℕ-injective (trans (toℕ-fromℕ (suc n)) (sym (trans (toℕ-suc (fromℕ n)) (cong suc (toℕ-fromℕ n)))))

  fromℕ-odd : ∀ n → fromℕ (suc (2 * n)) ≡ 1+[2 fromℕ n ]
  fromℕ-odd n = toℕ-injective (trans (toℕ-fromℕ _) (cong (λ m → suc (2 * m)) (sym (toℕ-fromℕ n))))

  fromℕ-even : ∀ n → fromℕ (2 * suc n) ≡ 2[1+ fromℕ n ]
  fromℕ-even n = toℕ-injective (trans (toℕ-fromℕ _) (cong (λ m → 2 * suc m) (sym (toℕ-fromℕ n))))

-- The second entry of the window at n is fusc (n + 1).
fusc-next : ∀ n → f₁ (window (fromℕ n)) ≡ fusc (suc n)
fusc-next n = sym (trans (cong (λ x → f₀ (window x)) (fromℕ-suc n)) (proj₁ (window-suc (fromℕ n))))

fusc-odd : ∀ n → fusc (suc (2 * n)) ≡ fusc n + fusc (suc n)
fusc-odd n rewrite fromℕ-odd n with window (fromℕ n) | fusc-next n
... | ⟨ a , b , c ⟩ | e = cong (a +_) e

fusc-even : ∀ n → fusc (2 * n) ≡ fusc n
fusc-even zero = refl
fusc-even (suc n) rewrite fromℕ-even n with window (fromℕ n) | fusc-next n
... | ⟨ a , b , c ⟩ | e = e

------------------------------------------------------------------------
-- Calkin–Wilf nodes are consecutive Stern values

-- The bit string as a binary number with an implicit leading 1,
-- least significant bit first.
value : List Bool → ℕ
value [] = 1
value (false ∷ ds) = 2 * value ds
value (true ∷ ds) = suc (2 * value ds)

node-fusc : ∀ ds → node ds ≡ (fusc (value ds) , fusc (suc (value ds)))
node-fusc [] = refl
node-fusc (false ∷ ds) rewrite node-fusc ds =
  cong₂ _,_ (sym (fusc-even (value ds))) (sym (fusc-odd (value ds)))
node-fusc (true ∷ ds) rewrite node-fusc ds =
  cong₂ _,_ (sym (fusc-odd (value ds)))
    (sym (trans (cong fusc (sym (cong suc (+-suc v (v + 0))))) (fusc-even (suc v))))
  where v = value ds

fusc-coprime : ∀ ds → Coprime (fusc (value ds)) (fusc (suc (value ds)))
fusc-coprime ds = subst (λ p → Coprime (proj₁ p) (proj₂ p)) (node-fusc ds) (node-coprime ds)

fusc-onto-coprime : ∀ a b (pa : 1 ≤ a) (pb : 1 ≤ b) (c : Coprime a b) →
  let n = value (path a b pa pb c) in fusc n ≡ a × fusc (suc n) ≡ b
fusc-onto-coprime a b pa pb c with node-path a b pa pb c
... | e rewrite node-fusc (path a b pa pb c) = cong proj₁ e , cong proj₂ e

------------------------------------------------------------------------
-- Values along the right spine

private
  ones : ℕ → List Bool
  ones zero = []
  ones (suc k) = true ∷ ones k

  node-ones : ∀ k → node (ones k) ≡ (suc k , 1)
  node-ones zero = refl
  node-ones (suc k) rewrite node-ones k = cong (_, 1) (+-comm (suc k) 1)

  value-ones : ∀ k → suc (value (ones k)) ≡ 2 ^ suc k
  value-ones zero = refl
  value-ones (suc k) = begin
    suc (suc (2 * v))   ≡⟨ cong suc (+-suc v (v + 0)) ⟨
    2 * suc v           ≡⟨ cong (2 *_) (value-ones k) ⟩
    2 * 2 ^ suc k       ∎
    where open ≡-Reasoning
          v = value (ones k)

-- fusc (2ʳ - 1) = r and fusc (2ʳ) = 1.
fusc-mersenne : ∀ r → fusc (2 ^ r ∸ 1) ≡ r
fusc-mersenne zero = refl
fusc-mersenne (suc k) = begin
  fusc (2 ^ suc k ∸ 1)          ≡⟨ cong (λ m → fusc (m ∸ 1)) (value-ones k) ⟨
  fusc (value (ones k))         ≡⟨ cong proj₁ (trans (sym (node-fusc (ones k))) (node-ones k)) ⟩
  suc k                         ∎
  where open ≡-Reasoning

fusc-power : ∀ r → fusc (2 ^ r) ≡ 1
fusc-power zero = refl
fusc-power (suc k) = begin
  fusc (2 ^ suc k)              ≡⟨ cong fusc (value-ones k) ⟨
  fusc (suc (value (ones k)))   ≡⟨ cong proj₂ (trans (sym (node-fusc (ones k))) (node-ones k)) ⟩
  1                             ∎
  where open ≡-Reasoning
