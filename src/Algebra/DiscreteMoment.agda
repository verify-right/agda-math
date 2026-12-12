{-# OPTIONS --safe --without-K #-}
-- Sharp bounds and degrees of cumulative integer profiles.
--
-- A sharp bound a ≤ b with condition P (`SharpBound a b P`) records an
-- inequality together with an exact description of its equality case.
-- Sharp bounds compose (`sharp-trans`, conditions conjoined), add over a
-- finite range (`sharp-sum`, conditions ∀) and reverse under c − _
-- (`sharp-flip`). The base case: a sum of nonnegative integers is ≥ 0,
-- with equality iff every term is 0 (`sharp-sum-zero`).
-- A profile on the window {0, …, n} is f : ℕ → ℤ read with f(−1) = 0.
-- Its differences are Δf(0) = f(0), Δf(i+1) = f(i+1) − f(i), and its degree
-- is the first moment deg_n f = Σ_{i≤n} i·Δf(i). The differences telescope,
-- Σ_{i≤n} Δf(i) = f(n) (`telescope`), and summation by parts gives
-- deg_n f = n·f(n) − Σ_{i<n} f(i) (`by-parts`). Hence for f ≤ g on
-- {0, …, n−1} with f(n) = g(n): deg g ≤ deg f, with equality iff f = g on
-- {0, …, n−1} (`degree-compare`). Bounding each jump,
-- Δf(i) ≤ i·Δg(i) with condition P i, gives f(n) ≤ deg g with condition
-- ∀ i ≤ n, P i (`degree-local`).
-- Constructive finite-window counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/Algebra/DiscreteMoment.lean: `SharpBound`, `SharpBound.trans`,
--   `sharp_sum_zero`, `sharp_sum`, `Profile.sum_difference`, `degree_of_fin`,
--   `degree_compare`, `degree_of_local` (there on ℤ-indexed profiles that
--   are eventually constant; here eventual constancy is an explicit window).
-- Summation by parts in general form: `Algebra.AbelSummation`.
module Algebra.DiscreteMoment where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base using (ℤ; +_; 0ℤ; 1ℤ; _+_; _-_; _*_; -_; _≤_)
open import Data.Integer.Properties
  using (≤-refl; ≤-trans; ≤-antisym; +-mono-≤; +-monoʳ-≤; neg-mono-≤; +-identityʳ; +-identityˡ;
         i-j≡0⇒i≡j; i≤j⇒0≤j-i; +-inverseʳ; neg-injective)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

------------------------------------------------------------------------
-- Sharp bounds

record SharpBound (a b : ℤ) (P : Set) : Set where
  field
    le : a ≤ b
    equal→ : a ≡ b → P
    →equal : P → a ≡ b
open SharpBound public

-- x ≤ y is sharp with equality case x ≡ y.
sharp-≤ : ∀ {x y} → x ≤ y → SharpBound x y (x ≡ y)
sharp-≤ le = record { le = le ; equal→ = λ e → e ; →equal = λ e → e }

sharp-trans : ∀ {a b c P Q} → SharpBound a b P → SharpBound b c Q → SharpBound a c (P × Q)
sharp-trans h g = record
  { le = ≤-trans (le h) (le g)
  ; equal→ = λ e → let ab = ≤-antisym (le h) (subst (_ ≤_) (sym e) (le g)) in
      equal→ h ab , equal→ g (trans (sym ab) e)
  ; →equal = λ { (p , q) → trans (→equal h p) (→equal g q) } }

sharp-weaken : ∀ {a b} {P Q : Set} → SharpBound a b P → (P → Q) → (Q → P) → SharpBound a b Q
sharp-weaken h f g = record { le = le h ; equal→ = λ e → f (equal→ h e) ; →equal = λ q → →equal h (g q) }

sharp-cong : ∀ {a a′ b b′ P} → a ≡ a′ → b ≡ b′ → SharpBound a b P → SharpBound a′ b′ P
sharp-cong refl refl h = h

private
  cancelˡ : ∀ c {x y} → c + x ≡ c + y → x ≡ y
  cancelˡ c {x} {y} e = trans (back c x) (trans (cong (λ t → - c + t) e) (sym (back c y)))
    where
    back : ∀ c x → x ≡ - c + (c + x)
    back = solve-∀

-- a ≤ b reverses to c − b ≤ c − a, with the same equality case.
sharp-flip : ∀ {a b P} c → SharpBound a b P → SharpBound (c - b) (c - a) P
sharp-flip c h = record
  { le = +-monoʳ-≤ c (neg-mono-≤ (le h))
  ; equal→ = λ e → equal→ h (sym (neg-injective (cancelˡ c e)))
  ; →equal = λ p → cong (λ x → c - x) (sym (→equal h p)) }

------------------------------------------------------------------------
-- Finite sums

Σ< : ℕ → (ℕ → ℤ) → ℤ
Σ< zero f = 0ℤ
Σ< (suc n) f = Σ< n f + f n

private
  below : ∀ {i n} → i ℕ.< n → i ℕ.< suc n
  below = ℕ.m<n⇒m<1+n

  split : ∀ {P : ℕ → Set} {n} → (∀ i → i ℕ.< n → P i) → P n → ∀ i → i ℕ.< suc n → P i
  split {n = n} ps p i lt with ℕ.m<1+n⇒m<n∨m≡n lt
  ... | inj₁ i<n = ps i i<n
  ... | inj₂ refl = p

  Σ-sub : ∀ n f g → Σ< n g - Σ< n f ≡ Σ< n (λ i → g i - f i)
  Σ-sub zero f g = refl
  Σ-sub (suc n) f g = trans (step (Σ< n g) (Σ< n f) (g n) (f n)) (cong (_+ (g n - f n)) (Σ-sub n f g))
    where
    step : ∀ G F x y → (G + x) - (F + y) ≡ (G - F) + (x - y)
    step = solve-∀

-- Σ_{i<n} g(i) ≥ 0 for g ≥ 0, with equality iff g = 0 on {0, …, n−1}.
sharp-sum-zero : ∀ n (g : ℕ → ℤ) → (∀ i → i ℕ.< n → 0ℤ ≤ g i) →
  SharpBound 0ℤ (Σ< n g) (∀ i → i ℕ.< n → g i ≡ 0ℤ)
sharp-sum-zero zero g nonneg = record { le = ≤-refl ; equal→ = λ _ _ () ; →equal = λ _ → refl }
sharp-sum-zero (suc n) g nonneg = record
  { le = +-mono-≤ (le ih) x≥0
  ; equal→ = λ e → let s≡0 = ≤-antisym (≤-trans (subst (_≤ s + x) (+-identityʳ s) (+-monoʳ-≤ s x≥0)) (subst (s + x ≤_) (sym e) ≤-refl)) (le ih) in
      split (equal→ ih (sym s≡0)) (trans (sym (+-identityˡ x)) (trans (cong (_+ x) (sym s≡0)) (sym e)))
  ; →equal = λ zs → sym (cong₂ _+_ (sym (→equal ih (λ i lt → zs i (below lt)))) (zs n (ℕ.n<1+n n))) }
  where
  ih = sharp-sum-zero n g (λ i lt → nonneg i (below lt))
  s = Σ< n g
  x = g n
  x≥0 = nonneg n (ℕ.n<1+n n)

-- Pointwise sharp bounds add.
sharp-sum : ∀ n (f g : ℕ → ℤ) {P : ℕ → Set} → (∀ i → i ℕ.< n → SharpBound (f i) (g i) (P i)) →
  SharpBound (Σ< n f) (Σ< n g) (∀ i → i ℕ.< n → P i)
sharp-sum n f g {P} h = record
  { le = subst₂ _≤_ (+-identityʳ (Σ< n f)) (cancel′ (Σ< n f) (Σ< n g)) (+-monoʳ-≤ (Σ< n f) (subst (0ℤ ≤_) (sym (Σ-sub n f g)) (le diff)))
  ; equal→ = λ e → λ i lt → equal→ (h i lt) (sym (i-j≡0⇒i≡j (g i) (f i) (equal→ diff (sym (trans (sym (Σ-sub n f g)) (trans (cong (λ t → t - Σ< n f) (sym e)) (+-inverseʳ (Σ< n f))))) i lt)))
  ; →equal = λ ps → sym (i-j≡0⇒i≡j (Σ< n g) (Σ< n f) (trans (Σ-sub n f g) (sym (→equal diff (λ i lt → trans (cong (λ t → g i - t) (→equal (h i lt) (ps i lt))) (+-inverseʳ (g i))))))) }
  where
  diff = sharp-sum-zero n (λ i → g i - f i) (λ i lt → i≤j⇒0≤j-i (le (h i lt)))
  cancel′ : ∀ a b → a + (b - a) ≡ b
  cancel′ = solve-∀

------------------------------------------------------------------------
-- Profiles and degrees

Δ : (ℕ → ℤ) → ℕ → ℤ
Δ f zero = f zero
Δ f (suc i) = f (suc i) - f i

degree : ℕ → (ℕ → ℤ) → ℤ
degree n f = Σ< (suc n) (λ i → + i * Δ f i)

telescope : ∀ n f → Σ< (suc n) (Δ f) ≡ f n
telescope zero f = +-identityˡ (f zero)
telescope (suc n) f = trans (cong (_+ Δ f (suc n)) (telescope n f)) (step (f n) (f (suc n)))
  where
  step : ∀ a b → a + (b - a) ≡ b
  step = solve-∀

by-parts : ∀ n f → degree n f ≡ + n * f n - Σ< n f
by-parts zero f = base (f zero)
  where
  base : ∀ x → 0ℤ + 0ℤ * x ≡ 0ℤ * x - 0ℤ
  base = solve-∀
by-parts (suc n) f = trans (cong (_+ (+ suc n * Δ f (suc n))) (by-parts n f)) (step (+ n) (f n) (f (suc n)) (Σ< n f))
  where
  step : ∀ k a b S → (k * a - S) + (1ℤ + k) * (b - a) ≡ (1ℤ + k) * b - (S + a)
  step = solve-∀

-- f ≤ g before n and f(n) = g(n): deg g ≤ deg f, equality iff f = g before n.
degree-compare : ∀ n (f g : ℕ → ℤ) → (∀ i → i ℕ.< n → f i ≤ g i) → f n ≡ g n →
  SharpBound (degree n g) (degree n f) (∀ i → i ℕ.< n → f i ≡ g i)
degree-compare n f g le end =
  sharp-cong (sym (by-parts n g)) (trans (cong (λ x → + n * x - Σ< n f) (sym end)) (sym (by-parts n f)))
    (sharp-flip (+ n * g n) (sharp-sum n f g (λ i lt → sharp-≤ (le i lt))))

-- Jump-by-jump bounds: Δf(i) ≤ i·Δg(i) (condition P i) gives f(n) ≤ deg g.
degree-local : ∀ n (f g : ℕ → ℤ) {P : ℕ → Set} →
  (∀ i → i ℕ.< suc n → SharpBound (Δ f i) (+ i * Δ g i) (P i)) →
  SharpBound (f n) (degree n g) (∀ i → i ℕ.< suc n → P i)
degree-local n f g h = sharp-cong (telescope n f) refl (sharp-sum (suc n) (Δ f) (λ i → + i * Δ g i) h)
