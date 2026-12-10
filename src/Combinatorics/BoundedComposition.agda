{-# OPTIONS --safe --without-K #-}
-- Bounded compositions: words x ∈ {0, …, w−1}ⁿ with digit sum s.
--
--   Layer w n s = Σ[ x ∈ Vec (Fin w) n ] (digit sum of x ≡ s)
--   C w 0 s = [s = 0],   C w (n+1) s = Σ_{j<w, j≤s} C w n (s − j).
--
-- `layer : Layer w n s ↔ Fin (C w n s)` is an executable rank/unrank
-- pair. Proof: split off the first digit j (`first-digit`); the rest is a
-- layer of sum s − j, which exists only when j ≤ s (`Guard`), and the
-- blocks indexed by j are concatenated by `Counting.Blocks.blocks`.
-- Subtraction s ∸ j is only used after j ≤ s is established.
-- Provenance: agda-hash-signatures 73cf497,
--   src/HashSignatures/BoundedComposition.agda (`count`, `Layer`,
--   `splitLayer`, `joinLayer`; the same recurrence and first-digit split,
--   here completed to a bijection with Fin (C w n s)).
-- Reference: Zhang, Cui, Yu, ePrint 2023/850, Section 3.1.
module Combinatorics.BoundedComposition where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_)
open import Data.Nat.Properties using (_≟_; _≤?_; ≡-irrelevant; ≤-irrelevant; m+n∸m≡n; m+[n∸m]≡n; m≤m+n)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Relation.Binary.PropositionalEquality
open import Counting.Blocks using (total; Block; blocks)

digits : ∀ {w n} → Vec (Fin w) n → ℕ
digits [] = 0
digits (x ∷ xs) = toℕ x + digits xs

Layer : ℕ → ℕ → ℕ → Set
Layer w n s = Σ (Vec (Fin w) n) (λ x → digits x ≡ s)

-- k if the decision holds, 0 otherwise.
Guard : ∀ {p} {P : Set p} → Dec P → ℕ → ℕ
Guard (yes _) k = k
Guard (no _) k = 0

C : ℕ → ℕ → ℕ → ℕ
C w zero s = Guard (s ≟ 0) 1
C w (suc n) s = total (λ (j : Fin w) → Guard (toℕ j ≤? s) (C w n (s ∸ toℕ j)))

------------------------------------------------------------------------
-- Building blocks

private
  -- Fin (Guard d k) ≅ P × Fin k for a proposition P.
  guard : ∀ {p} {P : Set p} (d : Dec P) k → (∀ (a b : P) → a ≡ b) → Fin (Guard d k) ↔ (P × Fin k)
  guard (yes a) k irr = mk↔ₛ′ (λ i → a , i) proj₂ (λ (b , i) → cong (_, i) (irr a b)) (λ _ → refl)
  guard (no ¬a) k irr = mk↔ₛ′ (λ ()) (λ (a , _) → ⊥-elim (¬a a)) (λ (a , _) → ⊥-elim (¬a a)) (λ ())

  -- A word is its first digit j ≤ s and a layer of sum s − j.
  first-digit : ∀ {w n s} → Layer w (suc n) s ↔ Σ (Fin w) (λ j → toℕ j ≤ s × Layer w n (s ∸ toℕ j))
  first-digit {w} {n} {s} = mk↔ₛ′ to from to-from from-to
    where
    to : Layer w (suc n) s → Σ (Fin w) (λ j → toℕ j ≤ s × Layer w n (s ∸ toℕ j))
    to (x ∷ xs , e) = x , subst (toℕ x ≤_) e (m≤m+n (toℕ x) (digits xs)) , xs , trans (sym (m+n∸m≡n (toℕ x) (digits xs))) (cong (_∸ toℕ x) e)
    from : Σ (Fin w) (λ j → toℕ j ≤ s × Layer w n (s ∸ toℕ j)) → Layer w (suc n) s
    from (x , p , xs , e) = x ∷ xs , trans (cong (toℕ x +_) e) (m+[n∸m]≡n p)
    to-from : ∀ y → to (from y) ≡ y
    to-from (x , p , xs , e) = cong (λ (p , e) → x , p , xs , e) (cong₂ _,_ (≤-irrelevant _ _) (≡-irrelevant _ _))
    from-to : ∀ y → from (to y) ≡ y
    from-to (x ∷ xs , e) = cong (x ∷ xs ,_) (≡-irrelevant _ _)

  -- Σ over the first component of a pointwise bijection.
  Σ-map : ∀ {k} {A B : Fin k → Set} → (∀ j → A j ↔ B j) → Σ (Fin k) A ↔ Σ (Fin k) B
  Σ-map f = mk↔ₛ′ (λ (j , a) → j , Inverse.to (f j) a) (λ (j , b) → j , Inverse.from (f j) b)
    (λ (j , b) → cong (j ,_) (Inverse.strictlyInverseˡ (f j) b)) (λ (j , a) → cong (j ,_) (Inverse.strictlyInverseʳ (f j) a))

------------------------------------------------------------------------
-- The bijection

layer : ∀ w n s → Layer w n s ↔ Fin (C w n s)
layer w zero s with s ≟ 0
... | yes refl = mk↔ₛ′ (λ _ → zero) (λ _ → [] , refl) (λ { zero → refl }) (λ { ([] , refl) → refl })
... | no s≢0 = mk↔ₛ′ (λ { ([] , e) → ⊥-elim (s≢0 (sym e)) }) (λ ()) (λ ()) (λ { ([] , e) → ⊥-elim (s≢0 (sym e)) })
layer w (suc n) s = ↔-trans first-digit (↔-trans (Σ-map step) (blocks _))
  where
  step : ∀ j → (toℕ j ≤ s × Layer w n (s ∸ toℕ j)) ↔ Fin (Guard (toℕ j ≤? s) (C w n (s ∸ toℕ j)))
  step j = ↔-trans (mk↔ₛ′ (λ (p , l) → p , Inverse.to (layer w n _) l) (λ (p , i) → p , Inverse.from (layer w n _) i)
      (λ (p , i) → cong (p ,_) (Inverse.strictlyInverseˡ (layer w n _) i)) (λ (p , l) → cong (p ,_) (Inverse.strictlyInverseʳ (layer w n _) l)))
    (↔-sym (guard (toℕ j ≤? s) _ ≤-irrelevant))

rank : ∀ {w n s} → Layer w n s → Fin (C w n s)
rank {w} {n} {s} = Inverse.to (layer w n s)

unrank : ∀ {w n s} → Fin (C w n s) → Layer w n s
unrank {w} {n} {s} = Inverse.from (layer w n s)

------------------------------------------------------------------------
-- Tabulated evaluation

-- Row n of the recurrence for sums 0, …, S, computed from row n − 1.
-- Each row costs O(w·S) lookups instead of the exponential recursion.
module Table (w S : ℕ) where
  open import Data.Vec.Base using (lookup; tabulate)
  open import Data.Vec.Properties using (lookup∘tabulate)
  open import Data.Fin.Base using (fromℕ<)
  open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ<n)
  open import Data.Nat.Properties using (≤-<-trans; m∸n≤m)
  open import Counting.Blocks using (total-cong)

  below : ∀ (s : Fin (suc S)) j → toℕ s ∸ j Data.Nat.Base.< suc S
  below s j = ≤-<-trans (m∸n≤m (toℕ s) j) (toℕ<n s)

  next : Vec ℕ (suc S) → Fin (suc S) → ℕ
  next r s = total (λ (j : Fin w) → Guard (toℕ j ≤? toℕ s) (lookup r (fromℕ< (below s (toℕ j)))))

  row : ℕ → Vec ℕ (suc S)
  row zero = tabulate (λ s → C w zero (toℕ s))
  row (suc n) = tabulate (next (row n))

  row-correct : ∀ n (s : Fin (suc S)) → lookup (row n) s ≡ C w n (toℕ s)
  row-correct zero s = lookup∘tabulate (λ s → C w zero (toℕ s)) s
  row-correct (suc n) s = trans (lookup∘tabulate (next (row n)) s) (total-cong {w} λ j → guarded j (toℕ j ≤? toℕ s))
    where
    guarded : ∀ j (d : Dec (toℕ j ≤ toℕ s)) → Guard d (lookup (row n) (fromℕ< (below s (toℕ j)))) ≡ Guard d (C w n (toℕ s ∸ toℕ j))
    guarded j (yes _) = trans (row-correct n _) (cong (C w n) (toℕ-fromℕ< _))
    guarded j (no _) = refl

  fast : ℕ → Fin (suc S) → ℕ
  fast n s = lookup (row n) s
