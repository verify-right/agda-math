{-# OPTIONS --safe --without-K #-}
-- Concatenation of finite blocks: for sizes b : Fin n → ℕ,
--
--   Σ[ i ∈ Fin n ] Fin (b i)  ≅  Fin (b₀ + b₁ + … + b_{n−1})   (`blocks`).
--
-- `rank (i , k)` is the offset of block i (the prefix sum `offset b i`)
-- plus the local index k (`rank-value`); `unrank` removes whole blocks
-- with `splitAt`. Empty families and empty blocks need no special cases.
-- Consequences: the total is additive over concatenated families
-- (`total-++`) and invariant under reindexing the blocks by a bijection
-- (`total-permute`, from Fin m ≅ Fin n ⇒ m ≡ n); a family of block
-- families flattens to one block family (`flatten`).
-- Related: stdlib `Data.Fin.Properties.+↔⊎` (two blocks) and `*↔×`
--   (equal blocks); `Counting.Finite.vectors`.
module Counting.Blocks where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-assoc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; splitAt; _↑ˡ_; _↑ʳ_; join; cast)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt; toℕ-↑ˡ; toℕ-↑ʳ; toℕ-cast; toℕ-injective)
open import Data.Fin.Permutation using (↔⇒≡)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; map₁)
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Relation.Binary.PropositionalEquality hiding ([_])

-- b₀ + … + b_{n−1}.
total : ∀ {n} → (Fin n → ℕ) → ℕ
total {zero} b = 0
total {suc n} b = b zero + total (λ i → b (suc i))

-- b₀ + … + b_{i−1}.
offset : ∀ {n} → (Fin n → ℕ) → Fin n → ℕ
offset b zero = 0
offset b (suc i) = b zero + offset (λ j → b (suc j)) i

Block : ∀ {n} → (Fin n → ℕ) → Set
Block {n} b = Σ (Fin n) (λ i → Fin (b i))

rank : ∀ {n} (b : Fin n → ℕ) → Block b → Fin (total b)
rank {suc n} b (zero , k) = k ↑ˡ total (λ i → b (suc i))
rank {suc n} b (suc i , k) = b zero ↑ʳ rank (λ j → b (suc j)) (i , k)

-- Block j of b∘suc is block j + 1 of b.
next : ∀ {n} (b : Fin (suc n) → ℕ) → Block (λ j → b (suc j)) → Block b
next b (i , k) = suc i , k

unrank : ∀ {n} (b : Fin n → ℕ) → Fin (total b) → Block b
unrank {suc n} b x = [ (λ k → zero , k) , (λ y → next b (unrank (λ j → b (suc j)) y)) ] (splitAt (b zero) x)

rank-value : ∀ {n} (b : Fin n → ℕ) (p : Block b) → toℕ (rank b p) ≡ offset b (proj₁ p) + toℕ (proj₂ p)
rank-value {suc n} b (zero , k) = toℕ-↑ˡ k _
rank-value {suc n} b (suc i , k) = trans (toℕ-↑ʳ (b zero) _)
  (trans (cong (b zero +_) (rank-value (λ j → b (suc j)) (i , k))) (sym (+-assoc (b zero) _ _)))

unrank-rank : ∀ {n} (b : Fin n → ℕ) (p : Block b) → unrank b (rank b p) ≡ p
unrank-rank {suc n} b (zero , k) = cong [ (λ k → zero , k) , (λ y → next b (unrank (λ j → b (suc j)) y)) ] (splitAt-↑ˡ (b zero) k _)
unrank-rank {suc n} b (suc i , k) = trans
  (cong [ (λ k → zero , k) , (λ y → next b (unrank (λ j → b (suc j)) y)) ] (splitAt-↑ʳ (b zero) _ (rank (λ j → b (suc j)) (i , k))))
  (cong (next b) (unrank-rank (λ j → b (suc j)) (i , k)))

rank-unrank : ∀ {n} (b : Fin n → ℕ) (x : Fin (total b)) → rank b (unrank b x) ≡ x
rank-unrank {suc n} b x = trans (helper (splitAt (b zero) x)) (join-splitAt (b zero) _ x)
  where
  b′ = λ j → b (suc j)
  helper : ∀ s → rank b ([ (λ k → zero , k) , (λ y → next b (unrank b′ y)) ] s) ≡ join (b zero) (total b′) s
  helper (inj₁ k) = refl
  helper (inj₂ y) = cong (b zero ↑ʳ_) (rank-unrank b′ y)

blocks : ∀ {n} (b : Fin n → ℕ) → Block b ↔ Fin (total b)
blocks b = mk↔ₛ′ (rank b) (unrank b) (rank-unrank b) (unrank-rank b)

------------------------------------------------------------------------
-- Consequences for sizes

-- Reindexing the blocks by a bijection π does not change the total.
total-permute : ∀ {n} (b : Fin n → ℕ) (π : Fin n ↔ Fin n) → total (λ i → b (Inverse.to π i)) ≡ total b
total-permute b π = ↔⇒≡ (↔-trans (↔-sym (blocks (λ i → b (to i)))) (↔-trans reindex (blocks b)))
  where
  open Inverse π using (to; from; strictlyInverseˡ; strictlyInverseʳ)
  -- Pairs with equal block and equal local value are equal.
  pair : ∀ {c : Fin _ → ℕ} {i j} (k : Fin (c i)) (l : Fin (c j)) → i ≡ j → toℕ k ≡ toℕ l → _≡_ {A = Block c} (i , k) (j , l)
  pair k l refl e = cong (_ ,_) (toℕ-injective e)
  reindex : Block (λ i → b (to i)) ↔ Block b
  reindex = mk↔ₛ′ (λ (i , k) → to i , k) (λ (j , k) → from j , cast (cong b (sym (strictlyInverseˡ j))) k)
    (λ (j , k) → pair _ k (strictlyInverseˡ j) (toℕ-cast _ k))
    (λ (i , k) → pair _ k (strictlyInverseʳ i) (toℕ-cast _ k))

total-cong : ∀ {n} {b c : Fin n → ℕ} → (∀ i → b i ≡ c i) → total b ≡ total c
total-cong {zero} e = refl
total-cong {suc n} e = cong₂ _+_ (e zero) (total-cong (λ i → e (suc i)))

-- Concatenated families: the total is additive.
append : ∀ {m n} → (Fin m → ℕ) → (Fin n → ℕ) → Fin (m + n) → ℕ
append {m} b c x = [ b , c ] (splitAt m x)

total-++ : ∀ {m n} (b : Fin m → ℕ) (c : Fin n → ℕ) → total (append b c) ≡ total b + total c
total-++ {zero} b c = refl
total-++ {suc m} b c = trans (cong (b zero +_) (trans (total-cong shift) (total-++ (λ i → b (suc i)) c))) (sym (+-assoc (b zero) _ _))
  where
  shift : ∀ i → append b c (suc i) ≡ append (λ i → b (suc i)) c i
  shift i with splitAt m i
  ... | inj₁ _ = refl
  ... | inj₂ _ = refl

-- Pairs in a block family are equal when indices and positions agree.
block-pair : ∀ {k} {L : Fin k → ℕ} {i j} (u : Fin (L i)) (u′ : Fin (L j)) → i ≡ j → toℕ u ≡ toℕ u′ →
  _≡_ {A = Block L} (i , u) (j , u′)
block-pair u u′ refl e = cong (_ ,_) (toℕ-injective e)

-- Σ_c Σ_{j < m c} Fin (L c j) ≅ Σ_{i < Σ m} Fin (L (unrank i)).
flatten : ∀ {k} (m : Fin k → ℕ) (L : ∀ c → Fin (m c) → ℕ) →
  Σ (Fin k) (λ c → Block (L c)) ↔ Block (λ i → L (proj₁ (unrank m i)) (proj₂ (unrank m i)))
flatten m L = mk↔ₛ′ to from to-from from-to
  where
  L′ = λ i → L (proj₁ (unrank m i)) (proj₂ (unrank m i))
  -- Fin (L c j) ≅ Fin (L′ (rank (c , j))) by a cast along unrank ∘ rank = id.
  fits : ∀ c j → L c j ≡ L′ (rank m (c , j))
  fits c j = cong (λ p → L (proj₁ p) (proj₂ p)) (sym (unrank-rank m (c , j)))
  to : Σ (Fin _) (λ c → Block (L c)) → Block L′
  to (c , j , u) = rank m (c , j) , cast (fits c j) u
  from : Block L′ → Σ (Fin _) (λ c → Block (L c))
  from (i , u) = proj₁ (unrank m i) , proj₂ (unrank m i) , u
  to-from : ∀ b → to (from b) ≡ b
  to-from (i , u) = block-pair _ u (rank-unrank m i) (toℕ-cast _ u)
  from-to : ∀ a → from (to a) ≡ a
  from-to (c , j , u) = go (unrank m (rank m (c , j))) (unrank-rank m (c , j)) (cast (fits c j) u) (toℕ-cast _ u)
    where
    go : ∀ p → p ≡ (c , j) → (u′ : Fin (L (proj₁ p) (proj₂ p))) → toℕ u′ ≡ toℕ u →
         _≡_ {A = Σ (Fin _) (λ c → Block (L c))} (proj₁ p , proj₂ p , u′) (c , j , u)
    go .(c , j) refl u′ e = cong (λ x → c , j , x) (toℕ-injective e)
