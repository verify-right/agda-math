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

------------------------------------------------------------------------
-- Chains are chains of the product order

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; m≤n⇒m∸n≡0; m+n∸m≡n; ⊓-monoˡ-≤; ∸-monoˡ-≤; n≤1+n)
open import Data.Fin.Properties using (toℕ≤pred[n]; injective⇒≤; toℕ-injective)

infix 4 _≼_
_≼_ : ∀ {t w} → Fin t × Fin w → Fin t × Fin w → Set
(i , a) ≼ (i′ , a′) = toℕ i ≤ toℕ i′ × toℕ a ≤ toℕ a′

private
  -- Hook position k is (min(k, t), k − t).
  hook-coordinates : ∀ {t w} (s : Fin (suc t) ⊎ Fin w) →
    toℕ (proj₁ (from-split {t} {w} s)) ≡ toℕ (join (suc t) w s) ⊓ t × toℕ (proj₂ (from-split {t} {w} s)) ≡ toℕ (join (suc t) w s) ∸ t
  hook-coordinates {t} {w} (inj₁ i) =
    sym (trans (cong (_⊓ t) (toℕ-↑ˡ i w)) (m≤n⇒m⊓n≡m (toℕ≤pred[n] i))) ,
    sym (trans (cong (_∸ t) (toℕ-↑ˡ i w)) (m≤n⇒m∸n≡0 (toℕ≤pred[n] i)))
  hook-coordinates {t} {w} (inj₂ a) =
    trans (toℕ-fromℕ t) (sym (trans (cong (_⊓ t) (toℕ-↑ʳ (suc t) a)) (m≥n⇒m⊓n≡n (≤-trans (n≤1+n t) (Data.Nat.Properties.m≤m+n (suc t) (toℕ a)))))) ,
    sym (trans (cong (_∸ t) (toℕ-↑ʳ (suc t) a)) (trans (cong (_∸ t) (sym (+-suc t (toℕ a)))) (m+n∸m≡n t (suc (toℕ a)))))

  hook-monotone : ∀ {t w} (k k′ : Fin (suc (t + w))) → toℕ k ≤ toℕ k′ →
    unpeel {t} {w} (inj₁ k) ≼ unpeel {t} {w} (inj₁ k′)
  hook-monotone {t} {w} k k′ k≤k′ =
    subst₂ _≤_ (sym (proj₁ (hook-coordinates s))) (sym (proj₁ (hook-coordinates s′))) (subst₂ (λ x y → x ⊓ t ≤ y ⊓ t) (sym e) (sym e′) (⊓-monoˡ-≤ t k≤k′)) ,
    subst₂ _≤_ (sym (proj₂ (hook-coordinates s))) (sym (proj₂ (hook-coordinates s′))) (subst₂ (λ x y → x ∸ t ≤ y ∸ t) (sym e) (sym e′) (∸-monoˡ-≤ t k≤k′))
    where
    s = splitAt (suc t) k
    s′ = splitAt (suc t) k′
    e : toℕ (join (suc t) w s) ≡ toℕ k
    e = cong toℕ (join-splitAt (suc t) w k)
    e′ : toℕ (join (suc t) w s′) ≡ toℕ k′
    e′ = cong toℕ (join-splitAt (suc t) w k′)

-- Along a chain, the grid elements increase.
chain-monotone : ∀ t w (j : Fin (t ⊓ w)) (u u′ : Fin (len t w j)) → toℕ u ≤ toℕ u′ →
  Inverse.from (chains t w) (j , u) ≼ Inverse.from (chains t w) (j , u′)
chain-monotone (suc t) (suc w) zero u u′ h = hook-monotone u u′ h
chain-monotone (suc t) (suc w) (suc j) u u′ h with chain-monotone t w j u u′ h
... | (h₁ , h₂) = subst₂ _≤_ (sym (toℕ-inject₁ _)) (sym (toℕ-inject₁ _)) h₁ , Data.Nat.Base.s≤s h₂

-- An antichain has at most min(t, w) elements: each chain meets it at
-- most once, so its chain index is injective.
Antichain : ∀ {k t w} → (Fin k → Fin t × Fin w) → Set
Antichain e = ∀ x y → e x ≼ e y → x ≡ y

antichain-bound : ∀ {k} t w (e : Fin k → Fin t × Fin w) → Antichain e → k ≤ t ⊓ w
antichain-bound {k} t w e anti = injective⇒≤ {f = index} injective
  where
  to = Inverse.to (chains t w)
  from = Inverse.from (chains t w)
  index : Fin k → Fin (t ⊓ w)
  index x = proj₁ (to (e x))
  back : ∀ x → from (to (e x)) ≡ e x
  back x = Inverse.strictlyInverseʳ (chains t w) (e x)
  -- Two positions on one chain are comparable.
  same : ∀ {j} (u u′ : Fin (len t w j)) → from (j , u) ≼ from (j , u′) ⊎ from (j , u′) ≼ from (j , u)
  same u u′ with Data.Nat.Properties.≤-total (toℕ u) (toℕ u′)
  ... | inj₁ h = inj₁ (chain-monotone t w _ u u′ h)
  ... | inj₂ h = inj₂ (chain-monotone t w _ u′ u h)
  compare : ∀ (p q : Block (len t w)) → proj₁ p ≡ proj₁ q → from p ≼ from q ⊎ from q ≼ from p
  compare (j , u) (.j , u′) refl = same u u′
  injective : ∀ {x y} → index x ≡ index y → x ≡ y
  injective {x} {y} eq with compare (to (e x)) (to (e y)) eq
  ... | inj₁ h = anti x y (subst₂ _≼_ (back x) (back y) h)
  ... | inj₂ h = sym (anti y x (subst₂ _≼_ (back y) (back x) h))
