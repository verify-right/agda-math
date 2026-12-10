{-# OPTIONS --safe --without-K #-}
-- Directed rounding along multiplication trees of truncated convolutions.
--
-- Fix a prefix length s and write ‖x‖ = Σ_{k<s} x_k. A rounding ρ maps
-- nonnegative sequences to nonnegative sequences below them, losing
-- prefix mass at most r: ‖x − ρx‖ ≤ r (`Rounding`). Flooring each of the
-- s retained coefficients to a multiple of 1/S is a rounding with
-- r = s/S.
-- A multiplication tree t computes exact t = h^(leaves t) by convolution,
-- and approx t from a lower approximation H of h, rounding after every
-- product. If 0 ≤ H ≤ h, ‖h‖ ≤ 1 and ‖h − H‖ ≤ e₀, then for every tree
--   0 ≤ approx t ≤ exact t coefficientwise                  (`lower`),
--   ‖exact t − approx t‖ ≤ bound t                          (`error`),
-- where bound leaf = e₀ and bound (t·u) = bound t + bound u + r, so
-- bound t = leaves(t)·e₀ + internal(t)·r (`bound-closed`). For a tree
-- computing hⁿ this is n·e₀ + (n − 1)·r; with e₀ = ℓ/S and r = s/S it is
-- (nℓ + (n − 1)s)/S. Repeated subtrees are counted once per occurrence.
-- Each node step is `Algebra.TruncatedConvolution.error-bound` plus the
-- rounding loss; the upper coefficient bounds are approx + error.
-- Source: certified evaluation of shell-count polynomials for HQC
--   decoding-failure estimates; elementary.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.RoundedConvolution {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-+)
open import Algebra.TruncatedConvolution R O
open import Algebra.Properties.Semiring.Mult semiring using (_×_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_)
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Level using (_⊔_)

Seq : Set c
Seq = ℕ → Carrier

Nonneg : Seq → Set ℓ′
Nonneg x = ∀ j → 0# ≤ x j

record Rounding (s : ℕ) (r : Carrier) : Set (c ⊔ ℓ′) where
  field
    ρ : Seq → Seq
    nonneg : ∀ x → Nonneg x → Nonneg (ρ x)
    below : ∀ x → Nonneg x → ∀ j → ρ x j ≤ x j
    loss : ∀ x → Nonneg x → sum s (λ j → x j - ρ x j) ≤ r

data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree

leaves internal : Tree → ℕ
leaves leaf = 1
leaves (node t u) = leaves t ℕ.+ leaves u
internal leaf = 0
internal (node t u) = suc (internal t ℕ.+ internal u)

private
  -- Convolution is monotone on nonnegative sequences.
  conv-mono : ∀ (F f G g : Seq) → Nonneg F → Nonneg g → (∀ j → F j ≤ f j) → (∀ j → G j ≤ g j) → ∀ k → conv F G k ≤ conv f g k
  conv-mono F f G g F≥0 g≥0 F≤f G≤g k = prefix-≤ (suc k) λ a →
    ≤-trans (*-mono-nonneg (F≥0 a) (G≤g (k ∸ a)))
      (≤-trans (≤-reflexive (*-comm _ _)) (≤-trans (*-mono-nonneg (g≥0 (k ∸ a)) (F≤f a)) (≤-reflexive (*-comm _ _))))

  conv-nonneg : ∀ (f g : Seq) → Nonneg f → Nonneg g → Nonneg (conv f g)
  conv-nonneg f g f≥0 g≥0 k = prefix-nonneg (suc k) λ a →
    ≤-trans (≤-reflexive (sym (zeroʳ (f a)))) (*-mono-nonneg (f≥0 a) (g≥0 (k ∸ a)))

  sub-nonneg : ∀ {x y} → y ≤ x → 0# ≤ x - y
  sub-nonneg {x} {y} y≤x = ≤-trans (≤-reflexive (sym (-‿inverseʳ y))) (+-mono y≤x ≤-refl)

  one-one : ∀ {x y} → 0# ≤ x → x ≤ 1# → y ≤ 1# → x * y ≤ 1#
  one-one {x} {y} x≥0 x≤1 y≤1 = ≤-trans (*-mono-nonneg x≥0 y≤1) (≤-trans (≤-reflexive (*-identityʳ x)) x≤1)

module _ {s : ℕ} {r e₀ : Carrier} (Rd : Rounding s r) (h H : Seq)
  (h≥0 : Nonneg h) (H≥0 : Nonneg H) (H≤h : ∀ j → H j ≤ h j)
  (h≤1 : sum s h ≤ 1#) (e₀-bound : sum s (λ j → h j - H j) ≤ e₀) where

  open Rounding Rd

  exact approx : Tree → Seq
  exact leaf = h
  exact (node t u) = conv (exact t) (exact u)
  approx leaf = H
  approx (node t u) = ρ (conv (approx t) (approx u))

  bound : Tree → Carrier
  bound leaf = e₀
  bound (node t u) = bound t + bound u + r

  exact-nonneg : ∀ t → Nonneg (exact t)
  exact-nonneg leaf = h≥0
  exact-nonneg (node t u) = conv-nonneg _ _ (exact-nonneg t) (exact-nonneg u)

  exact-mass : ∀ t → sum s (exact t) ≤ 1#
  exact-mass leaf = h≤1
  exact-mass (node t u) = ≤-trans (prefix-product s (exact t) (exact u) (exact-nonneg t) (exact-nonneg u))
    (one-one (prefix-nonneg s (exact-nonneg t)) (exact-mass t) (exact-mass u))

  -- Coefficientwise lower approximation.
  lower : ∀ t → Nonneg (approx t) ∧ (∀ j → approx t j ≤ exact t j)
  lower leaf = H≥0 , H≤h
  lower (node t u) =
    let F≥0 , F≤f = lower t
        G≥0 , G≤g = lower u
    in nonneg _ (conv-nonneg _ _ F≥0 G≥0)
     , λ j → ≤-trans (below _ (conv-nonneg _ _ F≥0 G≥0) j) (conv-mono _ _ _ _ F≥0 (exact-nonneg u) F≤f G≤g j)

  -- Prefix error.
  error : ∀ t → sum s (λ j → exact t j - approx t j) ≤ bound t
  error leaf = e₀-bound
  error (node t u) = ≤-trans (≤-reflexive split)
      (+-mono (≤-trans (error-bound s f F g G (λ j → sub-nonneg (proj₂ (lower t) j)) F≥0
                         (λ j → sub-nonneg (proj₂ (lower u) j)) (exact-nonneg u) (exact-mass u)
                         (≤-trans (prefix-≤ s (proj₂ (lower t))) (exact-mass t)))
                (+-mono (error t) (error u)))
              (loss X (conv-nonneg F G F≥0 (proj₁ (lower u)))))
    where
    f = exact t
    F = approx t
    g = exact u
    G = approx u
    F≥0 = proj₁ (lower t)
    X = conv F G
    split : sum s (λ k → conv f g k - ρ X k)
          ≈ sum s (λ k → conv (λ a → f a - F a) g k + conv F (λ b → g b - G b) k) + sum s (λ k → X k - ρ X k)
    split = trans (sum-cong s (λ k → trans (+-congʳ (difference f F g G k))
        (solve 4 (λ a b x y → (a :+ b :+ x) :- y := (a :+ b) :+ (x :- y)) refl
          (conv (λ a → f a - F a) g k) (conv F (λ b → g b - G b) k) (X k) (ρ X k))))
      (sum-+ s _ _)

  -- bound t = leaves(t)·e₀ + internal(t)·r.
  bound-closed : ∀ t → bound t ≈ leaves t × e₀ + internal t × r
  bound-closed leaf = trans (sym (+-identityʳ e₀)) (+-congʳ (sym (+-identityʳ e₀)))
  bound-closed (node t u) = trans (+-congʳ (+-cong (bound-closed t) (bound-closed u)))
    (trans (solve 5 (λ a b c d r → (a :+ c) :+ (b :+ d) :+ r := (a :+ b) :+ (r :+ (c :+ d))) refl
      (leaves t × e₀) (leaves u × e₀) (internal t × r) (internal u × r) r)
    (sym (+-cong (×-homo-+ e₀ (leaves t) (leaves u)) (trans (×-suc r (internal t ℕ.+ internal u)) (+-congˡ (×-homo-+ r (internal t) (internal u)))))))
    where open import Algebra.Properties.Semiring.Mult semiring using (×-homo-+)
          ×-suc : ∀ x n → suc n × x ≈ x + n × x
          ×-suc x n = refl
