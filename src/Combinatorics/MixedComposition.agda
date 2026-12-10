{-# OPTIONS --safe --without-K #-}
-- Bounded compositions with unequal radices, and unions of layers.
--
-- For radices w₀, …, w_{n−1}, a word has digits xᵢ < wᵢ. With
--   C [] s = [s = 0],  C (w ∷ ws) s = Σ_{j<w, j≤s} C ws (s − j),
-- `layer` ranks the words of digit sum s: Layer ws s ≅ Fin (C ws s). The
-- proof is that of `Combinatorics.BoundedComposition` (first-digit split,
-- `Counting.Blocks`), with the radix read off the head of the list.
-- A union of layers s ∈ {s₀, …} (any family t : Fin k → ℕ of sums) is
-- ranked by concatenating the layers (`union`).
-- Source: ePrint 2025/1332, Section 2.1; ePrint 2023/850, Section 3.
module Combinatorics.MixedComposition where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_)
open import Data.Nat.Properties using (_≟_; _≤?_; ≡-irrelevant; ≤-irrelevant; m+n∸m≡n; m+[n∸m]≡n; m≤m+n)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Relation.Binary.PropositionalEquality
open import Counting.Blocks using (total; Block; blocks)
open import Combinatorics.BoundedComposition using (Guard)

Word : List ℕ → Set
Word [] = ⊤
Word (w ∷ ws) = Fin w × Word ws

digits : ∀ {ws} → Word ws → ℕ
digits {[]} _ = 0
digits {w ∷ ws} (x , xs) = toℕ x + digits xs

Layer : List ℕ → ℕ → Set
Layer ws s = Σ (Word ws) (λ x → digits x ≡ s)

C : List ℕ → ℕ → ℕ
C [] s = Guard (s ≟ 0) 1
C (w ∷ ws) s = total (λ (j : Fin w) → Guard (toℕ j ≤? s) (C ws (s ∸ toℕ j)))

-- Fin (Guard d k) is P × Fin k (used by the table-driven ranks).
guard : ∀ {p} {P : Set p} (d : Dec P) k → (∀ (a b : P) → a ≡ b) → Fin (Guard d k) ↔ (P × Fin k)
guard (yes a) k irr = mk↔ₛ′ (λ i → a , i) proj₂ (λ (b , i) → cong (_, i) (irr a b)) (λ _ → refl)
guard (no ¬a) k irr = mk↔ₛ′ (λ ()) (λ (a , _) → ⊥-elim (¬a a)) (λ (a , _) → ⊥-elim (¬a a)) (λ ())

private

  first-digit : ∀ {w ws s} → Layer (w ∷ ws) s ↔ Σ (Fin w) (λ j → toℕ j ≤ s × Layer ws (s ∸ toℕ j))
  first-digit {w} {ws} {s} = mk↔ₛ′ to from to-from from-to
    where
    to : Layer (w ∷ ws) s → Σ (Fin w) (λ j → toℕ j ≤ s × Layer ws (s ∸ toℕ j))
    to ((x , xs) , e) = x , subst (toℕ x ≤_) e (m≤m+n (toℕ x) (digits xs)) , xs , trans (sym (m+n∸m≡n (toℕ x) (digits xs))) (cong (_∸ toℕ x) e)
    from : Σ (Fin w) (λ j → toℕ j ≤ s × Layer ws (s ∸ toℕ j)) → Layer (w ∷ ws) s
    from (x , p , xs , e) = (x , xs) , trans (cong (toℕ x +_) e) (m+[n∸m]≡n p)
    to-from : ∀ y → to (from y) ≡ y
    to-from (x , p , xs , e) = cong (λ (p , e) → x , p , xs , e) (cong₂ _,_ (≤-irrelevant _ _) (≡-irrelevant _ _))
    from-to : ∀ y → from (to y) ≡ y
    from-to ((x , xs) , e) = cong ((x , xs) ,_) (≡-irrelevant _ _)

  Σ-map : ∀ {k} {A B : Fin k → Set} → (∀ j → A j ↔ B j) → Σ (Fin k) A ↔ Σ (Fin k) B
  Σ-map f = mk↔ₛ′ (λ (j , a) → j , Inverse.to (f j) a) (λ (j , b) → j , Inverse.from (f j) b)
    (λ (j , b) → cong (j ,_) (Inverse.strictlyInverseˡ (f j) b)) (λ (j , a) → cong (j ,_) (Inverse.strictlyInverseʳ (f j) a))

layer : ∀ ws s → Layer ws s ↔ Fin (C ws s)
layer [] s with s ≟ 0
... | yes refl = mk↔ₛ′ (λ _ → zero) (λ _ → tt , refl) (λ { zero → refl }) (λ { (tt , e) → cong (tt ,_) (≡-irrelevant refl e) })
... | no s≢0 = mk↔ₛ′ (λ { (tt , e) → ⊥-elim (s≢0 (sym e)) }) (λ ()) (λ ()) (λ { (tt , e) → ⊥-elim (s≢0 (sym e)) })
layer (w ∷ ws) s = ↔-trans first-digit (↔-trans (Σ-map step) (blocks _))
  where
  step : ∀ j → (toℕ j ≤ s × Layer ws (s ∸ toℕ j)) ↔ Fin (Guard (toℕ j ≤? s) (C ws (s ∸ toℕ j)))
  step j = ↔-trans (mk↔ₛ′ (λ (p , l) → p , Inverse.to (layer ws _) l) (λ (p , i) → p , Inverse.from (layer ws _) i)
      (λ (p , i) → cong (p ,_) (Inverse.strictlyInverseˡ (layer ws _) i)) (λ (p , l) → cong (p ,_) (Inverse.strictlyInverseʳ (layer ws _) l)))
    (↔-sym (guard (toℕ j ≤? s) _ ≤-irrelevant))

-- Words whose digit sum is one of t₀, …, t_{k−1}, ranked consecutively.
union : ∀ ws {k} (t : Fin k → ℕ) → Σ (Fin k) (λ i → Layer ws (t i)) ↔ Fin (total (λ i → C ws (t i)))
union ws t = ↔-trans (Σ-map (λ i → layer ws (t i))) (blocks (λ i → C ws (t i)))
