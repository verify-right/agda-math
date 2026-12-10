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
-- Consequences: an antichain has at most as many elements as there are
-- chains (`at-most-chains`), the layer sizes C(s) increase up to the
-- middle (`Unimodal.unimodal`), and no antichain is larger than a middle
-- layer (`Middle.maximum`).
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

------------------------------------------------------------------------
-- Unimodality and the middle layer.

open import Combinatorics.MixedComposition using (Layer; C; layer)
open import Data.Fin.Base using (fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Nat.Properties using (≤-trans; +-monoʳ-<; m≤m+n; ≡-irrelevant; suc-injective; <-≤-trans; ≤-reflexive; +-monoˡ-≤; +-suc; m+[n∸m]≡n)

module Unimodal (vs : List ℕ) where
  private
    D = scd vs
    to = Inverse.to (iso D)
    from = Inverse.from (iso D)

    pos : ∀ {c c′} {a : Fin (len D c)} {a′ : Fin (len D c′)} → _≡_ {A = Block (len D)} (c , a) (c′ , a′) → toℕ a ≡ toℕ a′
    pos refl = refl

    index : ∀ {c c′} {a : Fin (len D c)} {a′ : Fin (len D c′)} → _≡_ {A = Block (len D)} (c , a) (c′ , a′) → c ≡ c′
    index refl = refl

    same : ∀ {c c′} (a : Fin (len D c)) (a′ : Fin (len D c′)) → c ≡ c′ → toℕ a ≡ toℕ a′ → _≡_ {A = Block (len D)} (c , a) (c′ , a′)
    same a a′ refl e = cong (_ ,_) (toℕ-injective e)

  module Up (s : ℕ) (below : 2 * s < sum vs) where
    -- Position u + 1 exists on the chain of a word of digit sum s.
    room : ∀ x → digits x ≡ s → suc (toℕ (proj₂ (to x))) < len D (proj₁ (to x))
    room x e = gap (start D (proj₁ (to x))) (toℕ (proj₂ (to x))) (len D (proj₁ (to x)))
      (trans (sym (rank-ok D x)) e) (symmetric D (proj₁ (to x)))
      where
      open import Data.Nat.Properties using (+-cancelˡ-≤; module ≤-Reasoning)
      open ≤-Reasoning using (begin_; step-≡-⟩; step-≡-⟨; step-≤; _∎)
      gap : ∀ st u l → st + u ≡ s → st + st + l ≡ suc (sum vs) → suc (suc u) ≤ l
      gap st u l a b = +-cancelˡ-≤ (st + st) (suc (suc u)) l (begin
        st + st + suc (suc u)      ≡⟨ e₁ st u ⟩
        suc (suc (st + st + u))    ≤⟨ s≤s (s≤s (subst (st + st + u ≤_) (e₂ st u) (m≤m+n (st + st + u) u))) ⟩
        suc (suc (2 * (st + u)))   ≡⟨ cong (λ t → suc (suc (2 * t))) a ⟩
        suc (suc (2 * s))          ≤⟨ s≤s below ⟩
        suc (sum vs)                ≡⟨ sym b ⟩
        st + st + l ∎)
        where
        e₁ : ∀ st u → st + st + suc (suc u) ≡ suc (suc (st + st + u))
        e₁ = solve-∀
        e₂ : ∀ st u → st + st + u + u ≡ 2 * (st + u)
        e₂ = solve-∀

    step : Layer (map suc vs) s → Layer (map suc vs) (suc s)
    step (x , e) = from (c , fromℕ< (room x e)) , trans (rank-ok D _) (trans (cong (λ b → start D (proj₁ b) + toℕ (proj₂ b)) (Inverse.strictlyInverseˡ (iso D) _))
        (trans (cong (start D c +_) (toℕ-fromℕ< (room x e))) (trans (+-suc (start D c) _) (cong suc (trans (sym (rank-ok D x)) e)))))
      where c = proj₁ (to x)

    step-injective : ∀ {p q} → step p ≡ step q → p ≡ q
    step-injective {x , e} {y , f} eq = layer-≡ (trans (sym (Inverse.strictlyInverseʳ (iso D) x)) (trans (cong from tx≡ty) (Inverse.strictlyInverseʳ (iso D) y)))
      where
      moved : _≡_ {A = Block (len D)} (proj₁ (to x) , fromℕ< (room x e)) (proj₁ (to y) , fromℕ< (room y f))
      moved = trans (sym (Inverse.strictlyInverseˡ (iso D) _)) (trans (cong (λ l → to (proj₁ l)) eq) (Inverse.strictlyInverseˡ (iso D) _))
      tx≡ty : to x ≡ to y
      tx≡ty = same (proj₂ (to x)) (proj₂ (to y)) (index moved)
        (suc-injective (trans (sym (toℕ-fromℕ< (room x e))) (trans (pos moved) (toℕ-fromℕ< (room y f)))))
      layer-≡ : x ≡ y → (x , e) ≡ (y , f)
      layer-≡ refl = cong (x ,_) (≡-irrelevant e f)

  -- C(s) ≤ C(s + 1) below the middle.
  unimodal : ∀ s → 2 * s < sum vs → C (map suc vs) s ≤ C (map suc vs) (suc s)
  unimodal s below = injective⇒≤ {f = λ i → Inverse.to (layer (map suc vs) (suc s)) (Up.step s below (Inverse.from (layer (map suc vs) s) i))} injective
    where
    injective : ∀ {i j} → _ → i ≡ j
    injective {i} {j} eq = trans (sym (Inverse.strictlyInverseˡ (layer (map suc vs) s) i))
      (trans (cong (Inverse.to (layer (map suc vs) s)) (Up.step-injective s below
        (trans (sym (Inverse.strictlyInverseʳ (layer (map suc vs) (suc s)) _)) (trans (cong (Inverse.from (layer (map suc vs) (suc s))) eq) (Inverse.strictlyInverseʳ (layer (map suc vs) (suc s)) _)))))
      (Inverse.strictlyInverseˡ (layer (map suc vs) s) j))


-- Every chain crosses the middle digit sum m (2m ≤ Σvᵢ ≤ 2m + 1) once,
-- so there are at most C(m) chains, and no antichain is larger.
module Middle (vs : List ℕ) (m : ℕ) (lower : 2 * m ≤ sum vs) (upper : sum vs ≤ suc (2 * m)) where
  private
    D = scd vs
    to = Inverse.to (iso D)
    from = Inverse.from (iso D)

  open import Data.Nat.Properties using (≰⇒>; ≤-trans; +-mono-≤; m∸n+n≡m; m+[n∸m]≡n; +-monoʳ-≤; ≤-refl; <⇒≱; <-≤-trans)
  open import Data.Empty using (⊥-elim)
  open import Relation.Nullary using (yes; no)

  private
    half : ∀ a b → a + a ≤ suc (b + b) → a ≤ b
    half zero b _ = z≤n
    half (suc a) zero (s≤s h) = ⊥-elim (Data.Nat.Properties.<⇒≱ (s≤s z≤n) (subst (_≤ 0) (+-suc a a) h))
    half (suc a) (suc b) (s≤s h) = s≤s (half a b (Data.Nat.Properties.≤-pred (subst₂ _≤_ (+-suc a a) (+-suc (suc b) b) h)))

    half< : ∀ a b → a + a < b + b → a < b
    half< a b h with b Data.Nat.Properties.≤? a
    ... | yes b≤a = ⊥-elim (<⇒≱ h (+-mono-≤ b≤a b≤a))
    ... | no b≰a = ≰⇒> b≰a

    twice : ∀ x → 2 * x ≡ x + x
    twice x = cong (x +_) (Data.Nat.Properties.+-identityʳ x)

    starts : ∀ c → start D c ≤ m
    starts c = half (start D c) m (Data.Nat.Properties.≤-pred (begin
      suc (start D c + start D c)         ≡⟨ Data.Nat.Properties.+-comm 1 _ ⟩
      start D c + start D c + 1           ≤⟨ +-monoʳ-≤ (start D c + start D c) (nonempty D c) ⟩
      start D c + start D c + len D c     ≡⟨ symmetric D c ⟩
      suc (sum vs)                         ≤⟨ s≤s upper ⟩
      suc (suc (2 * m))                   ≡⟨ cong (λ t → suc (suc t)) (twice m) ⟩
      suc (suc (m + m)) ∎))
      where open Data.Nat.Properties.≤-Reasoning using (begin_; step-≡-⟩; step-≤; _∎)

    ends : ∀ c → m < start D c + len D c
    ends c = half< m (start D c + len D c) (begin-strict
      m + m                               ≡⟨ sym (twice m) ⟩
      2 * m                               ≤⟨ lower ⟩
      sum vs                               <⟨ s≤s ≤-refl ⟩
      suc (sum vs)                         ≡⟨ sym (symmetric D c) ⟩
      start D c + start D c + len D c     ≤⟨ Data.Nat.Properties.m≤m+n _ (len D c) ⟩
      start D c + start D c + len D c + len D c ≡⟨ e (start D c) (len D c) ⟩
      start D c + len D c + (start D c + len D c) ∎)
      where
      open Data.Nat.Properties.≤-Reasoning using (begin-strict_; step-≡-⟩; step-≡-⟨; step-≤; step-<; _∎)
      e : ∀ s l → s + s + l + l ≡ s + l + (s + l)
      e = solve-∀

  middle : Fin (k D) → Layer (map suc vs) m
  middle c = from (c , fromℕ< bound) , trans (rank-ok D _) (trans (cong (λ b → start D (proj₁ b) + toℕ (proj₂ b)) (Inverse.strictlyInverseˡ (iso D) _))
    (trans (cong (start D c +_) (toℕ-fromℕ< bound)) (m+[n∸m]≡n (starts c))))
    where
    bound : m ∸ start D c < len D c
    bound = Data.Nat.Properties.+-cancelˡ-< (start D c) _ _ (subst (_< start D c + len D c) (sym (m+[n∸m]≡n (starts c))) (ends c))

  chains-≤-middle : k D ≤ C (map suc vs) m
  chains-≤-middle = injective⇒≤ {f = λ c → Inverse.to (layer (map suc vs) m) (middle c)} injective
    where
    injective : ∀ {c c′} → _ → c ≡ c′
    injective {c} {c′} eq = trans (sym (cong proj₁ (Inverse.strictlyInverseˡ (iso D) _)))
      (trans (cong (λ l → proj₁ (to (proj₁ l))) (trans (sym (Inverse.strictlyInverseʳ (layer (map suc vs) m) (middle c))) (trans (cong (Inverse.from (layer (map suc vs) m)) eq) (Inverse.strictlyInverseʳ (layer (map suc vs) m) (middle c′)))))
        (cong proj₁ (Inverse.strictlyInverseˡ (iso D) _)))

  -- No antichain is larger than the middle layer.
  maximum : ∀ {a} (e : Fin a → MWord vs) → Antichain e → a ≤ C (map suc vs) m
  maximum e anti = ≤-trans (at-most-chains vs e anti) chains-≤-middle

