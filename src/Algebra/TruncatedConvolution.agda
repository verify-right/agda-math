{-# OPTIONS --safe --without-K #-}
-- Error propagation through truncated convolution.
--
-- For coefficient sequences f, g, (f ∗ g)_k = Σ_{a ≤ k} f_a g_{k−a}, and
-- prefix masses ‖h‖_s = Σ_{k<s} h_k.
--   ‖f ∗ g‖_s = Σ_{a<s} f_a ‖g‖_{s−a}                          (`prefix-conv`),
--   f ∗ g − F ∗ G = (f − F) ∗ g + F ∗ (g − G)                  (`difference`),
-- and for nonnegative f − F, g − G, F, g with ‖g‖_s ≤ 1, ‖F‖_s ≤ 1
-- (in an ordered ring),
--   ‖f ∗ g − F ∗ G‖_s ≤ ‖f − F‖_s + ‖g − G‖_s                  (`error-bound`).
-- So lower approximations F ≤ f, G ≤ g of normalized coefficient arrays
-- keep a lower approximation of the product whose prefix error adds.
-- Source: certified evaluation of shell-count polynomials (HQC decoding
--   failure analysis); elementary.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.TruncatedConvolution {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-last; sum-+; sum-scaleˡ)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_)

conv : (ℕ → Carrier) → (ℕ → Carrier) → ℕ → Carrier
conv f g k = sum (suc k) (λ a → f a * g (k ∸ a))

private
  sum-cong< : ∀ n {f g : ℕ → Carrier} → (∀ j → j < n → f j ≈ g j) → sum n f ≈ sum n g
  sum-cong< zero h = refl
  sum-cong< (suc n) h = +-cong (h 0 (s≤s z≤n)) (sum-cong< n (λ j j<n → h (suc j) (s≤s j<n)))

prefix-conv : ∀ f g n → sum n (conv f g) ≈ sum n (λ a → f a * sum (n ∸ a) g)
prefix-conv f g zero = refl
prefix-conv f g (suc n) = begin
  sum (suc n) (conv f g)
    ≈⟨ sum-last n (conv f g) ⟩
  sum n (conv f g) + conv f g n
    ≈⟨ +-congʳ (prefix-conv f g n) ⟩
  sum n (λ a → f a * sum (n ∸ a) g) + sum (suc n) (λ a → f a * g (n ∸ a))
    ≈⟨ +-congˡ (sum-last n (λ a → f a * g (n ∸ a))) ⟩
  sum n (λ a → f a * sum (n ∸ a) g) + (sum n (λ a → f a * g (n ∸ a)) + f n * g (n ∸ n))
    ≈⟨ sym (+-assoc _ _ _) ⟩
  sum n (λ a → f a * sum (n ∸ a) g) + sum n (λ a → f a * g (n ∸ a)) + f n * g (n ∸ n)
    ≈⟨ +-cong (sym (sum-+ n _ _)) (*-congˡ (reflexive (P.cong g (ℕP.n∸n≡0 n)))) ⟩
  sum n (λ a → f a * sum (n ∸ a) g + f a * g (n ∸ a)) + f n * g 0
    ≈⟨ +-cong (sum-cong< n (λ a a<n → trans (sym (distribˡ (f a) _ _)) (*-congˡ (trans (sym (sum-last (n ∸ a) g)) (reflexive (P.cong (λ t → sum t g) (P.sym (ℕP.+-∸-assoc 1 (ℕP.<⇒≤ a<n))))))))) (*-congˡ (trans (sym (+-identityʳ (g 0))) (reflexive (P.cong (λ t → sum t g) (P.sym (ℕP.m+n∸n≡m 1 n)))))) ⟩
  sum n (λ a → f a * sum (suc n ∸ a) g) + f n * sum (suc n ∸ n) g
    ≈⟨ sym (sum-last n (λ a → f a * sum (suc n ∸ a) g)) ⟩
  sum (suc n) (λ a → f a * sum (suc n ∸ a) g) ∎

-- f ∗ g = (f − F) ∗ g + F ∗ (g − G) + F ∗ G.
difference : ∀ f F g G k → conv f g k ≈ conv (λ a → f a - F a) g k + conv F (λ b → g b - G b) k + conv F G k
difference f F g G k = trans (sum-cong (suc k) (λ a → solve 4 (λ x X y Y → x :* y := (x :- X) :* y :+ X :* (y :- Y) :+ X :* Y) refl (f a) (F a) (g (k ∸ a)) (G (k ∸ a))))
  (trans (sum-+ (suc k) (λ a → (f a - F a) * g (k ∸ a) + F a * (g (k ∸ a) - G (k ∸ a))) (λ a → F a * G (k ∸ a)))
    (+-congʳ (sum-+ (suc k) (λ a → (f a - F a) * g (k ∸ a)) (λ a → F a * (g (k ∸ a) - G (k ∸ a))))))

private
  open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
  open Properties O using (≤-refl)

  sum-mono : ∀ n {f g : ℕ → Carrier} → (∀ j → f j ≤ g j) → sum n f ≤ sum n g
  sum-mono zero h = ≤-refl
  sum-mono (suc n) h = +-mono (h 0) (sum-mono n (λ j → h (suc j)))

  sum-nonneg : ∀ n {f : ℕ → Carrier} → (∀ j → 0# ≤ f j) → 0# ≤ sum n f
  sum-nonneg zero h = ≤-refl
  sum-nonneg (suc n) h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h 0) (sum-nonneg n (λ j → h (suc j))))

  -- Prefix masses of a nonnegative sequence grow with the length.
  prefix-mono : ∀ {t s} (h : ℕ → Carrier) → (∀ j → 0# ≤ h j) → t ℕ.≤ s → sum t h ≤ sum s h
  prefix-mono {t} {s} h nonneg t≤s = ≤-trans (≤-reflexive (sym (+-identityʳ _)))
    (≤-trans (+-mono ≤-refl (sum-nonneg (s ∸ t) (λ j → nonneg (t ℕ.+ j))))
      (≤-reflexive (trans (sym (sum-split t (s ∸ t) h)) (reflexive (P.cong (λ u → sum u h) (ℕP.m+[n∸m]≡n t≤s))))))
    where open import Algebra.RangeSum semiring using (sum-split)

  -- ‖p ∗ q‖_s ≤ ‖p‖_s · ‖q‖_s for nonnegative p, q.
  conv-bound : ∀ s (p q : ℕ → Carrier) → (∀ j → 0# ≤ p j) → (∀ j → 0# ≤ q j) → sum s (conv p q) ≤ sum s p * sum s q
  conv-bound s p q p≥0 q≥0 = ≤-trans (≤-reflexive (prefix-conv p q s))
    (≤-trans (sum-mono< s (λ a a<s → *-mono-nonneg (p≥0 a) (prefix-mono q q≥0 (ℕP.m∸n≤m s a))))
      (≤-reflexive (sum-scaleʳ s (sum s q) p)))
    where
    open import Algebra.RangeSum semiring using (sum-scaleʳ)
    sum-mono< : ∀ n {f g : ℕ → Carrier} → (∀ j → j < n → f j ≤ g j) → sum n f ≤ sum n g
    sum-mono< zero h = ≤-refl
    sum-mono< (suc n) h = +-mono (h 0 (s≤s z≤n)) (sum-mono< n (λ j j<n → h (suc j) (s≤s j<n)))

  times-one : ∀ {x y} → 0# ≤ x → y ≤ 1# → x * y ≤ x
  times-one {x} {y} x≥0 y≤1 = ≤-trans (*-mono-nonneg x≥0 y≤1) (≤-reflexive (*-identityʳ x))

error-bound : ∀ s (f F g G : ℕ → Carrier) →
  (∀ j → 0# ≤ f j - F j) → (∀ j → 0# ≤ F j) → (∀ j → 0# ≤ g j - G j) → (∀ j → 0# ≤ g j) →
  sum s g ≤ 1# → sum s F ≤ 1# →
  sum s (λ k → conv (λ a → f a - F a) g k + conv F (λ b → g b - G b) k) ≤ sum s (λ a → f a - F a) + sum s (λ b → g b - G b)
error-bound s f F g G df F≥0 dg g≥0 g≤1 F≤1 = ≤-trans (≤-reflexive (sum-+ s (conv (λ a → f a - F a) g) (conv F (λ b → g b - G b))))
  (+-mono (≤-trans (conv-bound s (λ a → f a - F a) g df g≥0) (times-one (sum-nonneg s df) g≤1))
          (≤-trans (conv-bound s F (λ b → g b - G b) F≥0 dg) (≤-trans (≤-reflexive (*-comm _ _)) (times-one (sum-nonneg s dg) F≤1))))

-- Prefix inequalities, exported for reuse.
prefix-product : ∀ s (p q : ℕ → Carrier) → (∀ j → 0# ≤ p j) → (∀ j → 0# ≤ q j) → sum s (conv p q) ≤ sum s p * sum s q
prefix-product = conv-bound

prefix-nonneg : ∀ n {f : ℕ → Carrier} → (∀ j → 0# ≤ f j) → 0# ≤ sum n f
prefix-nonneg = sum-nonneg

prefix-≤ : ∀ n {f g : ℕ → Carrier} → (∀ j → f j ≤ g j) → sum n f ≤ sum n g
prefix-≤ = sum-mono
