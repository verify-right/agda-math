{-# OPTIONS --safe --without-K #-}
-- Symmetric chain decomposition of the words (Fin (v+1))ⁿ, graded by the
-- digit sum (de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk).
--
-- A decomposition (`SCD n`) is a bijection of the words with
-- Σ_{c < k} Fin (len c) such that the word at position u of chain c has
-- digit sum start c + u (`rank`), and every chain is symmetric about the
-- middle digit sum n·v/2: 2·start c + len c = n·v + 1 (`symmetric`).
-- Step (`extend`): a word of length n + 1 is a word x of length n and a
-- last digit d. If x lies on chain c at position u, then (u, d) lies in the
-- grid Fin (len c) × Fin (v+1), which `Combinatorics.SymmetricChain.chains`
-- splits into symmetric chains; their indices (c, j) are flattened by
-- `Counting.Blocks.blocks`.
-- Reference: N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk,
--   On the set of divisors of a number, Nieuw Arch. Wiskunde (2) 23 (1951)
--   191–193; ePrint 2023/850, Theorem 4.
open import Data.Nat.Base using (ℕ)
module Combinatorics.SymmetricChainProduct (v : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties using (+-assoc; +-comm; +-suc; *-suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; cast)
open import Data.Fin.Properties using (toℕ-cast; toℕ-injective)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Counting.Blocks using (Block; total; blocks; rank; unrank; unrank-rank; rank-unrank)
import Combinatorics.SymmetricChain as SC
open import Combinatorics.BoundedComposition using (digits)

w : ℕ
w = suc v

-- Words are ordered coordinatewise.
infix 4 _≼_
_≼_ : ∀ {n} → Vec (Fin w) n → Vec (Fin w) n → Set
_≼_ = Pointwise (λ a b → toℕ a ≤ toℕ b)

record SCD (n : ℕ) : Set where
  field
    k : ℕ
    len start : Fin k → ℕ
    iso : Vec (Fin w) n ↔ Block len
    rank-ok : ∀ x → digits x ≡ start (proj₁ (Inverse.to iso x)) + toℕ (proj₂ (Inverse.to iso x))
    symmetric : ∀ c → start c + start c + len c ≡ suc (n * v)
    nonempty : ∀ c → 1 ≤ len c
    monotone : ∀ c (u u′ : Fin (len c)) → toℕ u ≤ toℕ u′ → Inverse.from iso (c , u) ≼ Inverse.from iso (c , u′)
open SCD

base : SCD 0
base = record
  { k = 1 ; len = λ _ → 1 ; start = λ _ → 0
  ; iso = mk↔ₛ′ (λ _ → zero , zero) (λ _ → []) (λ { (zero , zero) → refl }) (λ { [] → refl })
  ; rank-ok = λ { [] → refl }
  ; symmetric = λ _ → refl
  ; nonempty = λ _ → s≤s z≤n
  ; monotone = λ { zero zero zero _ → [] } }

private
  -- Pairs in a block family are equal when indices and positions agree.
  pair : ∀ {k} {L : Fin k → ℕ} {i j} (u : Fin (L i)) (u′ : Fin (L j)) → i ≡ j → toℕ u ≡ toℕ u′ → _≡_ {A = Block L} (i , u) (j , u′)
  pair u u′ refl e = cong (_ ,_) (toℕ-injective e)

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
    to-from (i , u) = pair _ u (rank-unrank m i) (toℕ-cast _ u)
    from-to : ∀ a → from (to a) ≡ a
    from-to (c , j , u) = go (unrank m (rank m (c , j))) (unrank-rank m (c , j)) (cast (fits c j) u) (toℕ-cast _ u)
      where
      go : ∀ p → p ≡ (c , j) → (u′ : Fin (L (proj₁ p) (proj₂ p))) → toℕ u′ ≡ toℕ u →
           _≡_ {A = Σ (Fin _) (λ c → Block (L c))} (proj₁ p , proj₂ p , u′) (c , j , u)
      go .(c , j) refl u′ e = cong (λ x → c , j , x) (toℕ-injective e)

  arithmetic : ∀ n s j lc Lj → suc (Lj + 2 * j) ≡ lc + suc v → s + s + lc ≡ suc (n * v) →
    s + j + (s + j) + Lj ≡ suc (suc n * v)
  arithmetic n s j lc Lj a b = suc-injective (begin
    suc (s + j + (s + j) + Lj)   ≡⟨ e₁ s j Lj ⟩
    s + s + suc (Lj + 2 * j)     ≡⟨ cong (s + s +_) a ⟩
    s + s + (lc + suc v)         ≡⟨ sym (+-assoc (s + s) lc (suc v)) ⟩
    s + s + lc + suc v           ≡⟨ cong (_+ suc v) b ⟩
    suc (n * v) + suc v          ≡⟨ e₂ n v ⟩
    suc (suc (suc n * v)) ∎)
    where
    open ≡-Reasoning
    open import Data.Nat.Properties using (suc-injective)
    e₁ : ∀ s j Lj → suc (s + j + (s + j) + Lj) ≡ s + s + suc (Lj + 2 * j)
    e₁ = solve-∀
    e₂ : ∀ n v → suc (n * v) + suc v ≡ suc (suc (suc n * v))
    e₂ = solve-∀

  split-word : ∀ {n} → Vec (Fin w) (suc n) ↔ (Vec (Fin w) n × Fin w)
  split-word = mk↔ₛ′ (λ { (d ∷ xs) → xs , d }) (λ (xs , d) → d ∷ xs) (λ _ → refl) (λ { (d ∷ xs) → refl })

extend : ∀ {n} → SCD n → SCD (suc n)
extend {n} D = record
  { k = total m
  ; len = L′
  ; start = start′
  ; iso = iso′
  ; rank-ok = rank-ok′
  ; symmetric = symmetric′
  ; nonempty = λ i → positive (len D (proj₁ (unrank m i))) w (proj₂ (unrank m i))
  ; monotone = monotone′ }
  where
  positive : ∀ t w (j : Fin (t ⊓ w)) → 1 ≤ SC.len t w j
  positive (suc t) (suc w) zero = s≤s z≤n
  positive (suc t) (suc w) (suc j) = positive t w j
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

  first : Vec (Fin w) (suc n) ↔ (Block (len D) × Fin w)
  first = ↔-trans split-word (mk↔ₛ′ (λ (xs , d) → Inverse.to (iso D) xs , d) (λ (b , d) → Inverse.from (iso D) b , d)
    (λ (b , d) → cong (_, d) (Inverse.strictlyInverseˡ (iso D) b)) (λ (xs , d) → cong (_, d) (Inverse.strictlyInverseʳ (iso D) xs)))

  iso′ : Vec (Fin w) (suc n) ↔ Block L′
  iso′ = ↔-trans first (↔-trans grids (flatten m L))

  rank-ok′ : ∀ x → digits x ≡ start′ (proj₁ (Inverse.to iso′ x)) + toℕ (proj₂ (Inverse.to iso′ x))
  rank-ok′ (d ∷ xs) = begin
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
  ... | (u≤ , d≤) = d≤ ∷ monotone D _ _ _ u≤

  symmetric′ : ∀ i → start′ i + start′ i + L′ i ≡ suc (suc n * v)
  symmetric′ i = arithmetic n (start D c) (toℕ j) (len D c) (L c j) (SC.chain-length (len D c) w j) (symmetric D c)
    where c = proj₁ (unrank m i)
          j = proj₂ (unrank m i)

scd : ∀ n → SCD n
scd zero = base
scd (suc n) = extend (scd n)

------------------------------------------------------------------------
-- Unimodality: moving one step up every chain

open import Data.Nat.Properties using (≤-trans; +-monoʳ-<; m≤m+n; ≡-irrelevant; suc-injective; <-≤-trans; ≤-reflexive; +-monoˡ-≤)
open import Data.Fin.Base using (fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; injective⇒≤)
open import Combinatorics.BoundedComposition using (Layer; C; layer)

module _ (n : ℕ) where
  private
    D = scd n
    to = Inverse.to (iso D)
    from = Inverse.from (iso D)

    pos : ∀ {c c′} {a : Fin (len D c)} {a′ : Fin (len D c′)} → _≡_ {A = Block (len D)} (c , a) (c′ , a′) → toℕ a ≡ toℕ a′
    pos refl = refl

    index : ∀ {c c′} {a : Fin (len D c)} {a′ : Fin (len D c′)} → _≡_ {A = Block (len D)} (c , a) (c′ , a′) → c ≡ c′
    index refl = refl

    same : ∀ {c c′} (a : Fin (len D c)) (a′ : Fin (len D c′)) → c ≡ c′ → toℕ a ≡ toℕ a′ → _≡_ {A = Block (len D)} (c , a) (c′ , a′)
    same a a′ refl e = cong (_ ,_) (toℕ-injective e)

  module Up (s : ℕ) (below : 2 * s < n * v) where
    -- Position u + 1 exists on the chain of a word of digit sum s.
    room : ∀ x → digits x ≡ s → suc (toℕ (proj₂ (to x))) < len D (proj₁ (to x))
    room x e = gap (start D (proj₁ (to x))) (toℕ (proj₂ (to x))) (len D (proj₁ (to x)))
      (trans (sym (rank-ok D x)) e) (symmetric D (proj₁ (to x)))
      where
      open import Data.Nat.Properties using (+-cancelˡ-≤; module ≤-Reasoning)
      open ≤-Reasoning using (begin_; step-≡-⟩; step-≡-⟨; step-≤; _∎)
      gap : ∀ st u l → st + u ≡ s → st + st + l ≡ suc (n * v) → suc (suc u) ≤ l
      gap st u l a b = +-cancelˡ-≤ (st + st) (suc (suc u)) l (begin
        st + st + suc (suc u)      ≡⟨ e₁ st u ⟩
        suc (suc (st + st + u))    ≤⟨ s≤s (s≤s (subst (st + st + u ≤_) (e₂ st u) (m≤m+n (st + st + u) u))) ⟩
        suc (suc (2 * (st + u)))   ≡⟨ cong (λ t → suc (suc (2 * t))) a ⟩
        suc (suc (2 * s))          ≤⟨ s≤s below ⟩
        suc (n * v)                ≡⟨ sym b ⟩
        st + st + l ∎)
        where
        e₁ : ∀ st u → st + st + suc (suc u) ≡ suc (suc (st + st + u))
        e₁ = solve-∀
        e₂ : ∀ st u → st + st + u + u ≡ 2 * (st + u)
        e₂ = solve-∀

    step : Layer w n s → Layer w n (suc s)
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

  -- C(w, n, s) ≤ C(w, n, s + 1) below the middle.
  unimodal : ∀ s → 2 * s < n * v → C w n s ≤ C w n (suc s)
  unimodal s below = injective⇒≤ {f = λ i → Inverse.to (layer w n (suc s)) (Up.step s below (Inverse.from (layer w n s) i))} injective
    where
    injective : ∀ {i j} → _ → i ≡ j
    injective {i} {j} eq = trans (sym (Inverse.strictlyInverseˡ (layer w n s) i))
      (trans (cong (Inverse.to (layer w n s)) (Up.step-injective s below
        (trans (sym (Inverse.strictlyInverseʳ (layer w n (suc s)) _)) (trans (cong (Inverse.from (layer w n (suc s))) eq) (Inverse.strictlyInverseʳ (layer w n (suc s)) _)))))
      (Inverse.strictlyInverseˡ (layer w n s) j))

------------------------------------------------------------------------
-- Antichains

Antichain : ∀ {a n} → (Fin a → Vec (Fin w) n) → Set
Antichain e = ∀ x y → e x ≼ e y → x ≡ y

module Antichains (n : ℕ) where
  private
    D = scd n
    to = Inverse.to (iso D)
    from = Inverse.from (iso D)
    back : ∀ x → from (to x) ≡ x
    back = Inverse.strictlyInverseʳ (iso D)

  -- Each chain meets an antichain at most once.
  at-most-chains : ∀ {a} (e : Fin a → Vec (Fin w) n) → Antichain e → a ≤ k D
  at-most-chains {a} e anti = injective⇒≤ {f = λ x → proj₁ (to (e x))} injective
    where
    comparable : ∀ (p q : Block (len D)) → proj₁ p ≡ proj₁ q → from p ≼ from q ⊎ from q ≼ from p
    comparable (c , u) (.c , u′) refl with Data.Nat.Properties.≤-total (toℕ u) (toℕ u′)
    ... | inj₁ h = inj₁ (monotone D c u u′ h)
    ... | inj₂ h = inj₂ (monotone D c u′ u h)
    injective : ∀ {x y} → proj₁ (to (e x)) ≡ proj₁ (to (e y)) → x ≡ y
    injective {x} {y} eq with comparable (to (e x)) (to (e y)) eq
    ... | inj₁ h = anti x y (subst₂ _≼_ (back (e x)) (back (e y)) h)
    ... | inj₂ h = sym (anti y x (subst₂ _≼_ (back (e y)) (back (e x)) h))

  -- Every chain crosses the middle digit sum m (2m ≤ n·v ≤ 2m + 1) once,
  -- so there are at most C(w, n, m) chains.
  module Middle (m : ℕ) (lower : 2 * m ≤ n * v) (upper : n * v ≤ suc (2 * m)) where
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
        suc (n * v)                         ≤⟨ s≤s upper ⟩
        suc (suc (2 * m))                   ≡⟨ cong (λ t → suc (suc t)) (twice m) ⟩
        suc (suc (m + m)) ∎))
        where open Data.Nat.Properties.≤-Reasoning using (begin_; step-≡-⟩; step-≤; _∎)

      ends : ∀ c → m < start D c + len D c
      ends c = half< m (start D c + len D c) (begin-strict
        m + m                               ≡⟨ sym (twice m) ⟩
        2 * m                               ≤⟨ lower ⟩
        n * v                               <⟨ s≤s ≤-refl ⟩
        suc (n * v)                         ≡⟨ sym (symmetric D c) ⟩
        start D c + start D c + len D c     ≤⟨ Data.Nat.Properties.m≤m+n _ (len D c) ⟩
        start D c + start D c + len D c + len D c ≡⟨ e (start D c) (len D c) ⟩
        start D c + len D c + (start D c + len D c) ∎)
        where
        open Data.Nat.Properties.≤-Reasoning using (begin-strict_; step-≡-⟩; step-≡-⟨; step-≤; step-<; _∎)
        e : ∀ s l → s + s + l + l ≡ s + l + (s + l)
        e = solve-∀

    middle : Fin (k D) → Layer w n m
    middle c = from (c , fromℕ< bound) , trans (rank-ok D _) (trans (cong (λ b → start D (proj₁ b) + toℕ (proj₂ b)) (Inverse.strictlyInverseˡ (iso D) _))
      (trans (cong (start D c +_) (toℕ-fromℕ< bound)) (m+[n∸m]≡n (starts c))))
      where
      bound : m ∸ start D c < len D c
      bound = Data.Nat.Properties.+-cancelˡ-< (start D c) _ _ (subst (_< start D c + len D c) (sym (m+[n∸m]≡n (starts c))) (ends c))

    chains-≤-middle : k D ≤ C w n m
    chains-≤-middle = injective⇒≤ {f = λ c → Inverse.to (layer w n m) (middle c)} injective
      where
      injective : ∀ {c c′} → _ → c ≡ c′
      injective {c} {c′} eq = trans (sym (cong proj₁ (Inverse.strictlyInverseˡ (iso D) _)))
        (trans (cong (λ l → proj₁ (to (proj₁ l))) (trans (sym (Inverse.strictlyInverseʳ (layer w n m) (middle c))) (trans (cong (Inverse.from (layer w n m)) eq) (Inverse.strictlyInverseʳ (layer w n m) (middle c′)))))
          (cong proj₁ (Inverse.strictlyInverseˡ (iso D) _)))

    -- No antichain is larger than the middle layer …
    maximum : ∀ {a} (e : Fin a → Vec (Fin w) n) → Antichain e → a ≤ C w n m
    maximum e anti = ≤-trans (at-most-chains e anti) chains-≤-middle

  -- … and every layer is an antichain: x ≼ y with equal digit sums forces x = y.
  private
    digits-mono : ∀ {l} {x y : Vec (Fin w) l} → x ≼ y → digits x ≤ digits y
    digits-mono [] = z≤n
    digits-mono (h ∷ hs) = Data.Nat.Properties.+-mono-≤ h (digits-mono hs)

  equal-sums : ∀ {l} {x y : Vec (Fin w) l} → x ≼ y → digits x ≡ digits y → x ≡ y
  equal-sums [] _ = refl
  equal-sums {x = d ∷ xs} {d′ ∷ ys} (h ∷ hs) e with Data.Nat.Properties.m≤n⇒m<n∨m≡n h
  ... | inj₁ d<d′ = ⊥-elim′ (Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.+-mono-<-≤ d<d′ (digits-mono hs)) e)
    where open import Data.Empty using () renaming (⊥-elim to ⊥-elim′)
  ... | inj₂ d≡d′ = cong₂ _∷_ (toℕ-injective d≡d′) (equal-sums hs (Data.Nat.Properties.+-cancelˡ-≡ (toℕ d) _ _ (trans e (cong (_+ digits ys) (sym d≡d′)))))

  layer-antichain : ∀ s → Antichain (λ (i : Fin (C w n s)) → proj₁ (Inverse.from (layer w n s) i))
  layer-antichain s i j h = trans (sym (Inverse.strictlyInverseˡ (layer w n s) i))
    (trans (cong (Inverse.to (layer w n s)) (pair-≡ (equal-sums h (trans (proj₂ (Inverse.from (layer w n s) i)) (sym (proj₂ (Inverse.from (layer w n s) j)))))))
      (Inverse.strictlyInverseˡ (layer w n s) j))
    where
    pair-≡ : proj₁ (Inverse.from (layer w n s) i) ≡ proj₁ (Inverse.from (layer w n s) j) → Inverse.from (layer w n s) i ≡ Inverse.from (layer w n s) j
    pair-≡ eq = go (Inverse.from (layer w n s) i) (Inverse.from (layer w n s) j) eq
      where go : ∀ (p q : Layer w n s) → proj₁ p ≡ proj₁ q → p ≡ q
            go (x , e) (.x , f) refl = cong (x ,_) (≡-irrelevant e f)
