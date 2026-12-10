{-# OPTIONS --safe --without-K #-}
-- Symmetric chain decompositions for unequal radices.
--
-- For radices v₀ + 1, …, v_{n−1} + 1, words have digits xᵢ ≤ vᵢ
-- (`Combinatorics.MixedComposition.Word`), graded by the digit sum, with
-- middle Σvᵢ/2. `scd vs` decomposes the words into chains such that the
-- word at position u of chain c has digit sum start c + u (`rank-ok`),
-- every chain is symmetric, 2·start c + len c = Σvᵢ + 1 (`symmetric`),
-- nonempty, and increasing in the coordinatewise order (`monotone`).
-- The step is that of `Combinatorics.SymmetricChainProduct` with the
-- radix of the new digit read off the list: a chain of length t times the
-- digit range Fin (v + 1) is the grid split by
-- `Combinatorics.SymmetricChain.chains t (v + 1)`.
-- Consequence: an antichain has at most as many elements as there are
-- chains (`at-most-chains`).
-- Reference: N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk,
--   On the set of divisors of a number, Nieuw Arch. Wiskunde (2) 23 (1951)
--   191–193 (products of chains of any lengths); ePrint 2023/850, Theorem 4.
module Combinatorics.SymmetricChainMixed where

open import Data.Nat.Base
open import Data.Nat.Properties using (+-assoc; ≤-total)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; cast)
open import Data.Fin.Properties using (toℕ-cast; toℕ-injective; injective⇒≤)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.ListAction using (sum)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Counting.Blocks using (Block; total; rank; unrank; unrank-rank; flatten)
import Combinatorics.SymmetricChain as SC
open import Combinatorics.MixedComposition using (Word; digits)

-- Words with digits xᵢ ≤ vᵢ.
MWord : List ℕ → Set
MWord vs = Word (map suc vs)

-- Coordinatewise order.
_≼_ : ∀ {vs} → MWord vs → MWord vs → Set
_≼_ {[]} _ _ = Data.Unit.Base.⊤
_≼_ {v ∷ vs} (a , x) (b , y) = toℕ a ≤ toℕ b × x ≼ y

record SCD (vs : List ℕ) : Set where
  field
    k : ℕ
    len start : Fin k → ℕ
    iso : MWord vs ↔ Block len
    rank-ok : ∀ x → digits x ≡ start (proj₁ (Inverse.to iso x)) + toℕ (proj₂ (Inverse.to iso x))
    symmetric : ∀ c → start c + start c + len c ≡ suc (sum vs)
    nonempty : ∀ c → 1 ≤ len c
    monotone : ∀ c (u u′ : Fin (len c)) → toℕ u ≤ toℕ u′ → Inverse.from iso (c , u) ≼ Inverse.from iso (c , u′)
open SCD

base : SCD []
base = record
  { k = 1 ; len = λ _ → 1 ; start = λ _ → 0
  ; iso = mk↔ₛ′ (λ _ → zero , zero) (λ _ → tt) (λ { (zero , zero) → refl }) (λ _ → refl)
  ; rank-ok = λ _ → refl
  ; symmetric = λ _ → refl
  ; nonempty = λ _ → s≤s z≤n
  ; monotone = λ { zero zero zero _ → tt } }

private
  arithmetic : ∀ v T s j lc Lj → suc (Lj + 2 * j) ≡ lc + suc v → s + s + lc ≡ suc T →
    s + j + (s + j) + Lj ≡ suc (v + T)
  arithmetic v T s j lc Lj a b = Data.Nat.Properties.suc-injective (begin
    suc (s + j + (s + j) + Lj)   ≡⟨ e₁ s j Lj ⟩
    s + s + suc (Lj + 2 * j)     ≡⟨ cong (s + s +_) a ⟩
    s + s + (lc + suc v)         ≡⟨ sym (+-assoc (s + s) lc (suc v)) ⟩
    s + s + lc + suc v           ≡⟨ cong (_+ suc v) b ⟩
    suc T + suc v                ≡⟨ e₂ T v ⟩
    suc (suc (v + T)) ∎)
    where
    open ≡-Reasoning
    import Data.Nat.Properties
    e₁ : ∀ s j Lj → suc (s + j + (s + j) + Lj) ≡ s + s + suc (Lj + 2 * j)
    e₁ = solve-∀
    e₂ : ∀ T v → suc T + suc v ≡ suc (suc (v + T))
    e₂ = solve-∀

  positive : ∀ t w (j : Fin (t ⊓ w)) → 1 ≤ SC.len t w j
  positive (suc t) (suc w) zero = s≤s z≤n
  positive (suc t) (suc w) (suc j) = positive t w j

extend : ∀ v {vs} → SCD vs → SCD (v ∷ vs)
extend v {vs} D = record
  { k = total m
  ; len = L′
  ; start = start′
  ; iso = iso′
  ; rank-ok = rank-ok′
  ; symmetric = symmetric′
  ; nonempty = λ i → positive (len D (proj₁ (unrank m i))) w (proj₂ (unrank m i))
  ; monotone = monotone′ }
  where
  w = suc v
  m : Fin (k D) → ℕ
  m c = len D c ⊓ w
  L : ∀ c → Fin (m c) → ℕ
  L c = SC.len (len D c) w
  L′ : Fin (total m) → ℕ
  L′ i = L (proj₁ (unrank m i)) (proj₂ (unrank m i))
  start′ : Fin (total m) → ℕ
  start′ i = start D (proj₁ (unrank m i)) + toℕ (proj₂ (unrank m i))

  grids : (Block (len D) × Fin w) ↔ Σ (Fin (k D)) (λ c → Block (L c))
  grids = mk↔ₛ′ (λ ((c , u) , d) → c , Inverse.to (SC.chains (len D c) w) (u , d))
                (λ (c , b) → (c , proj₁ (Inverse.from (SC.chains (len D c) w) b)) , proj₂ (Inverse.from (SC.chains (len D c) w) b))
                (λ (c , b) → cong (c ,_) (Inverse.strictlyInverseˡ (SC.chains (len D c) w) b))
                (λ ((c , u) , d) → cong (λ (u , d) → (c , u) , d) (Inverse.strictlyInverseʳ (SC.chains (len D c) w) (u , d)))

  first : MWord (v ∷ vs) ↔ (Block (len D) × Fin w)
  first = mk↔ₛ′ (λ (d , xs) → Inverse.to (iso D) xs , d) (λ (b , d) → d , Inverse.from (iso D) b)
    (λ (b , d) → cong (_, d) (Inverse.strictlyInverseˡ (iso D) b)) (λ (d , xs) → cong (d ,_) (Inverse.strictlyInverseʳ (iso D) xs))

  iso′ : MWord (v ∷ vs) ↔ Block L′
  iso′ = ↔-trans first (↔-trans grids (flatten m L))

  rank-ok′ : ∀ x → digits x ≡ start′ (proj₁ (Inverse.to iso′ x)) + toℕ (proj₂ (Inverse.to iso′ x))
  rank-ok′ (d , xs) = begin
    toℕ d + digits xs                         ≡⟨ cong (toℕ d +_) (rank-ok D xs) ⟩
    toℕ d + (start D c + toℕ u)               ≡⟨ e₁ (toℕ d) (start D c) (toℕ u) ⟩
    start D c + (toℕ u + toℕ d)               ≡⟨ cong (start D c +_) (SC.chain-rank (len D c) w (u , d)) ⟩
    start D c + (toℕ j + toℕ u″)              ≡⟨ sym (+-assoc (start D c) (toℕ j) (toℕ u″)) ⟩
    start D c + toℕ j + toℕ u″                ≡⟨ cong₂ _+_ (cong (λ p → start D (proj₁ p) + toℕ (proj₂ p)) (sym (unrank-rank m (c , j)))) (sym (toℕ-cast _ u″)) ⟩
    start′ (rank m (c , j)) + toℕ (cast _ u″) ∎
    where
    open ≡-Reasoning
    c = proj₁ (Inverse.to (iso D) xs)
    u = proj₂ (Inverse.to (iso D) xs)
    j = proj₁ (Inverse.to (SC.chains (len D c) w) (u , d))
    u″ = proj₂ (Inverse.to (SC.chains (len D c) w) (u , d))
    e₁ : ∀ a b c → a + (b + c) ≡ b + (c + a)
    e₁ = solve-∀

  monotone′ : ∀ i (p p′ : Fin (L′ i)) → toℕ p ≤ toℕ p′ → Inverse.from iso′ (i , p) ≼ Inverse.from iso′ (i , p′)
  monotone′ i p p′ h with SC.chain-monotone (len D c) w j p p′ h
    where c = proj₁ (unrank m i)
          j = proj₂ (unrank m i)
  ... | (u≤ , d≤) = d≤ , monotone D _ _ _ u≤

  symmetric′ : ∀ i → start′ i + start′ i + L′ i ≡ suc (v + sum vs)
  symmetric′ i = arithmetic v (sum vs) (start D c) (toℕ j) (len D c) (L c j) (SC.chain-length (len D c) w j) (symmetric D c)
    where c = proj₁ (unrank m i)
          j = proj₂ (unrank m i)

scd : ∀ vs → SCD vs
scd [] = base
scd (v ∷ vs) = extend v (scd vs)

------------------------------------------------------------------------
-- Antichains meet each chain at most once.

Antichain : ∀ {a vs} → (Fin a → MWord vs) → Set
Antichain e = ∀ x y → e x ≼ e y → x ≡ y

at-most-chains : ∀ {a} vs (e : Fin a → MWord vs) → Antichain e → a ≤ k (scd vs)
at-most-chains {a} vs e anti = injective⇒≤ {f = λ x → proj₁ (to (e x))} injective
  where
  D = scd vs
  to = Inverse.to (iso D)
  from = Inverse.from (iso D)
  back : ∀ x → from (to x) ≡ x
  back = Inverse.strictlyInverseʳ (iso D)
  comparable : ∀ (p q : Block (len D)) → proj₁ p ≡ proj₁ q → from p ≼ from q ⊎ from q ≼ from p
  comparable (c , u) (.c , u′) refl with ≤-total (toℕ u) (toℕ u′)
  ... | inj₁ h = inj₁ (monotone D c u u′ h)
  ... | inj₂ h = inj₂ (monotone D c u′ u h)
  injective : ∀ {x y} → proj₁ (to (e x)) ≡ proj₁ (to (e y)) → x ≡ y
  injective {x} {y} eq with comparable (to (e x)) (to (e y)) eq
  ... | inj₁ h = anti x y (subst₂ _≼_ (back (e x)) (back (e y)) h)
  ... | inj₂ h = sym (anti y x (subst₂ _≼_ (back (e y)) (back (e x)) h))
