{-# OPTIONS --safe --without-K #-}
-- Symmetric chain decomposition of the grid Fin t × Fin w, graded by
-- rank(i, a) = i + a.
--
-- The hook (0,0), …, (t−1,0), (t−1,1), …, (t−1,w−1) is a chain of
-- t + w − 1 elements whose ranks run through 0, …, t + w − 2 (`hook`).
-- What remains is the grid Fin (t−1) × Fin (w−1) with every rank raised
-- by one. Repeating gives chains j < min(t, w) of length
-- t + w − 1 − 2j (`chain-length`), starting at rank j and ending at rank
-- t + w − 2 − j, symmetric about the middle rank (t + w − 2)/2
-- (`chains`, `chain-rank`). Concatenation uses `Counting.Blocks`.
-- Chain j is (0,j), …, (t−1−j,j), (t−1−j,j+1), …, (t−1−j,w−1).
-- Reference: de Bruijn, van Ebbenhorst Tengbergen, Kruyswijk, Nieuw Arch.
--   Wiskunde 23 (1951) 191–193 (symmetric chains in divisor lattices);
--   ePrint 2023/850, Theorem 4.
module Combinatorics.SymmetricChain where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊓_; _∸_; _*_)
open import Data.Nat.Properties using (+-suc; +-assoc; +-comm; +-identityʳ)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ; inject₁; _↑ˡ_; _↑ʳ_; splitAt; join)
open import Data.Fin.Properties using (toℕ-fromℕ; toℕ-inject₁; toℕ-↑ˡ; toℕ-↑ʳ; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Relation.Binary.PropositionalEquality
open import Counting.Blocks using (Block; total; blocks)

rank : ∀ {t w} → Fin t × Fin w → ℕ
rank (i , a) = toℕ i + toℕ a

-- i : Fin (t+1) is the last element or comes from Fin t.
data View {t} : Fin (suc t) → Set where
  last : View (fromℕ t)
  inner : (i : Fin t) → View (inject₁ i)

view : ∀ {t} (i : Fin (suc t)) → View i
view {zero} zero = last
view {suc t} zero = inner zero
view {suc t} (suc i) with view i
... | last = last
... | inner j = inner (suc j)

------------------------------------------------------------------------
-- The hook

module _ {t w : ℕ} where
  Hook = Fin (suc (t + w))

  -- (i, 0) ↦ i; (t, a+1) ↦ t + 1 + a; (inject₁ i, a+1) ↦ inner (i, a).
  peel-suc : ∀ {i : Fin (suc t)} → View i → Fin w → Hook ⊎ (Fin t × Fin w)
  peel-suc last a = inj₁ (suc t ↑ʳ a)
  peel-suc (inner j) a = inj₂ (j , a)

  peel : Fin (suc t) × Fin (suc w) → Hook ⊎ (Fin t × Fin w)
  peel (i , zero) = inj₁ (i ↑ˡ w)
  peel (i , suc a) = peel-suc (view i) a

  from-split : Fin (suc t) ⊎ Fin w → Fin (suc t) × Fin (suc w)
  from-split (inj₁ i) = i , zero
  from-split (inj₂ a) = fromℕ t , suc a

  unpeel : Hook ⊎ (Fin t × Fin w) → Fin (suc t) × Fin (suc w)
  unpeel (inj₁ k) = from-split (splitAt (suc t) k)
  unpeel (inj₂ (j , a)) = inject₁ j , suc a

view-last : ∀ t → view (fromℕ t) ≡ last
view-last zero = refl
view-last (suc t) rewrite view-last t = refl

view-inner : ∀ {t} (j : Fin t) → view (inject₁ j) ≡ inner j
view-inner {suc t} zero = refl
view-inner {suc t} (suc j) rewrite view-inner j = refl

module _ {t w : ℕ} where
  unpeel-peel : ∀ p → unpeel {t} {w} (peel p) ≡ p
  unpeel-peel (i , zero) = cong from-split (splitAt-↑ˡ (suc t) i w)
  unpeel-peel (i , suc a) = go (view i)
    where
    go : ∀ {i : Fin (suc t)} (v : View i) → unpeel {t} {w} (peel-suc {t} {w} v a) ≡ (i , suc a)
    go last = cong from-split (splitAt-↑ʳ (suc t) w a)
    go (inner j) = refl

  peel-unpeel : ∀ x → peel {t} {w} (unpeel x) ≡ x
  peel-unpeel (inj₁ k) = trans (go (splitAt (suc t) k)) (cong inj₁ (join-splitAt (suc t) w k))
    where
    go : ∀ s → peel {t} {w} (from-split s) ≡ inj₁ (join (suc t) w s)
    go (inj₁ i) = refl
    go (inj₂ a) = cong (λ v → peel-suc {t} {w} v a) (view-last t)
  peel-unpeel (inj₂ (j , a)) = cong (λ v → peel-suc {t} {w} v a) (view-inner j)

  hook : (Fin (suc t) × Fin (suc w)) ↔ (Fin (suc (t + w)) ⊎ (Fin t × Fin w))
  hook = mk↔ₛ′ peel unpeel peel-unpeel unpeel-peel

  -- Hook positions are ranks; the inner grid is shifted up by one.
  peeled-rank : Fin (suc (t + w)) ⊎ (Fin t × Fin w) → ℕ
  peeled-rank (inj₁ k) = toℕ k
  peeled-rank (inj₂ q) = suc (rank q)

  hook-rank : ∀ p → rank p ≡ peeled-rank (peel p)
  hook-rank (i , zero) = trans (+-identityʳ (toℕ i)) (sym (toℕ-↑ˡ i w))
  hook-rank (i , suc a) = go (view i)
    where
    go : ∀ {i : Fin (suc t)} (v : View i) → toℕ i + suc (toℕ a) ≡ peeled-rank (peel-suc {t} {w} v a)
    go last = trans (cong (_+ suc (toℕ a)) (toℕ-fromℕ t)) (trans (+-suc t (toℕ a)) (sym (toℕ-↑ʳ (suc t) a)))
    go (inner j) = trans (cong (_+ suc (toℕ a)) (toℕ-inject₁ j)) (+-suc (toℕ j) (toℕ a))

------------------------------------------------------------------------
-- All chains

-- Length of chain j: t + w − 1 − 2j.
len : ∀ t w → Fin (t ⊓ w) → ℕ
len (suc t) (suc w) zero = suc (t + w)
len (suc t) (suc w) (suc j) = len t w j

chain-length : ∀ t w (j : Fin (t ⊓ w)) → suc (len t w j + 2 * toℕ j) ≡ t + w
chain-length (suc t) (suc w) zero = cong suc (trans (+-identityʳ (suc (t + w))) (sym (+-suc t w)))
chain-length (suc t) (suc w) (suc j) = trans (cong suc (shift (len t w j) (toℕ j)))
  (trans (cong (λ x → suc (suc x)) (chain-length t w j)) (cong suc (sym (+-suc t w))))
  where
  shift : ∀ l j → l + 2 * suc j ≡ suc (suc (l + 2 * j))
  shift l j = solve-∀′ l j
    where open import Data.Nat.Tactic.RingSolver using (solve-∀)
          solve-∀′ : ∀ l j → l + 2 * suc j ≡ suc (suc (l + 2 * j))
          solve-∀′ = solve-∀

-- Block j, position u ↦ the grid element; rank(element) = j + u.
chains : ∀ t w → (Fin t × Fin w) ↔ Block (len t w)
chains zero w = mk↔ₛ′ (λ ()) (λ ()) (λ ()) (λ ())
chains (suc t) zero = mk↔ₛ′ (λ ()) (λ ()) (λ ()) (λ ())
chains (suc t) (suc w) = ↔-trans hook (↔-trans sum (mk↔ₛ′ to from to-from from-to))
  where
  sum : (Fin (suc (t + w)) ⊎ (Fin t × Fin w)) ↔ (Fin (suc (t + w)) ⊎ Block (len t w))
  sum = mk↔ₛ′ (λ { (inj₁ k) → inj₁ k ; (inj₂ q) → inj₂ (Inverse.to (chains t w) q) })
              (λ { (inj₁ k) → inj₁ k ; (inj₂ b) → inj₂ (Inverse.from (chains t w) b) })
              (λ { (inj₁ k) → refl ; (inj₂ b) → cong inj₂ (Inverse.strictlyInverseˡ (chains t w) b) })
              (λ { (inj₁ k) → refl ; (inj₂ q) → cong inj₂ (Inverse.strictlyInverseʳ (chains t w) q) })
  to : Fin (suc (t + w)) ⊎ Block (len t w) → Block (len (suc t) (suc w))
  to (inj₁ k) = zero , k
  to (inj₂ (j , u)) = suc j , u
  from : Block (len (suc t) (suc w)) → Fin (suc (t + w)) ⊎ Block (len t w)
  from (zero , k) = inj₁ k
  from (suc j , u) = inj₂ (j , u)
  to-from : ∀ b → to (from b) ≡ b
  to-from (zero , k) = refl
  to-from (suc j , u) = refl
  from-to : ∀ x → from (to x) ≡ x
  from-to (inj₁ k) = refl
  from-to (inj₂ (j , u)) = refl

chain-rank : ∀ t w (p : Fin t × Fin w) → rank p ≡ toℕ (proj₁ (Inverse.to (chains t w) p)) + toℕ (proj₂ (Inverse.to (chains t w) p))
chain-rank (suc t) (suc w) p with peel {t} {w} p | hook-rank {t} {w} p
... | inj₁ k | e = e
... | inj₂ q | e = trans e (cong suc (chain-rank t w q))
