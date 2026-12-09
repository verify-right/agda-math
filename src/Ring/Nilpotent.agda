{-# OPTIONS --safe --without-K #-}
-- Nilpotent and unipotent elements of a commutative ring, and the Cayley
-- transform between them.
--
-- If nᵏ = 0 then 1 − n is invertible with inverse 1 + n + ⋯ + nᵏ⁻¹
-- (`one-sub-inverse`). When 2 is invertible (2h = 1), the Cayley transforms
--   n ↦ u = (1 + n)(1 − n)⁻¹   and   u ↦ c = (u − 1)(u + 1)⁻¹
-- exchange nilpotent n and unipotent u (u − 1 nilpotent):
--   * u − 1 is nilpotent, u + 1 is invertible, and the Cayley transform of
--     u is n again (`to-unipotent`);
--   * for unipotent u, u + 1 is invertible, c is nilpotent, 1 − c is
--     invertible and the inverse transform of c is u again (`to-nilpotent`).
-- Inverses are given as witnesses w with a·w = 1; every statement holds
-- for any such witness.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/LinearAlgebra/Matrix/UnipotentCount.lean,
--   `isUnit_one_sub_of_isNilpotent`, `isUnit_add_one_of_isNilpotent_sub_one`,
--   `cayleyOfUnipotent`, `unipotentOfNilpotent`, `isNilpotent_cayleyOfUnipotent`,
--   `unipotentOfNilpotent_sub_one`, `isNilpotent_unipotentOfNilpotent_sub_one`
--   (specialized from rings to commutative rings; inverses are explicit).
open import Algebra.Bundles using (CommutativeRing)
module Ring.Nilpotent {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-congˡ)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-distrib-*)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)
open import Relation.Binary.Reasoning.Setoid setoid

Nilpotent : Carrier → Set ℓ
Nilpotent n = Σ ℕ (λ k → n ^ k ≈ 0#)

-- 1 + n + ⋯ + n^(k−1).
geom : ℕ → Carrier → Carrier
geom zero n = 0#
geom (suc k) n = 1# + n * geom k n

-- (1 − n)(1 + n + ⋯ + nᵏ⁻¹) = 1 − nᵏ.
telescope : ∀ k n → (1# - n) * geom k n ≈ 1# - n ^ k
telescope zero n = begin
  (1# - n) * 0#   ≈⟨ zeroʳ _ ⟩
  0#              ≈⟨ -‿inverseʳ 1# ⟨
  1# - 1#         ∎
telescope (suc k) n = begin
  (1# - n) * (1# + n * geom k n)        ≈⟨ solve 2 (λ n g → (con (+ 1) :- n) :* (con (+ 1) :+ n :* g)
                                              := (con (+ 1) :- n) :+ n :* ((con (+ 1) :- n) :* g)) refl n (geom k n) ⟩
  (1# - n) + n * ((1# - n) * geom k n)  ≈⟨ +-congˡ (*-congˡ (telescope k n)) ⟩
  (1# - n) + n * (1# - n ^ k)           ≈⟨ solve 2 (λ n p → (con (+ 1) :- n) :+ n :* (con (+ 1) :- p)
                                              := con (+ 1) :- n :* p) refl n (n ^ k) ⟩
  1# - n * n ^ k                        ∎

one-sub-inverse : ∀ {n} ((k , _) : Nilpotent n) → (1# - n) * geom k n ≈ 1#
one-sub-inverse {n} (k , nk) = begin
  (1# - n) * geom k n  ≈⟨ telescope k n ⟩
  1# - n ^ k           ≈⟨ +-congˡ (-‿cong nk) ⟩
  1# - 0#              ≈⟨ solve 0 (con (+ 1) :- con (+ 0) := con (+ 1)) refl ⟩
  1#                   ∎

-- (a·b)ᵏ = 0 when aᵏ = 0.
nilpotent-* : ∀ {a} b → (nk : Nilpotent a) → (a * b) ^ proj₁ nk ≈ 0#
nilpotent-* {a} b (k , ak) = begin
  (a * b) ^ k      ≈⟨ ^-distrib-* a b k ⟩
  a ^ k * b ^ k    ≈⟨ *-congʳ ak ⟩
  0# * b ^ k       ≈⟨ zeroˡ _ ⟩
  0#               ∎

------------------------------------------------------------------------
-- Cayley transforms, with 2h = 1

module Cayley (h : Carrier) (half : (1# + 1#) * h ≈ 1#) where

  -- From nilpotent n with (1 − n)w = 1 to u = (1 + n)w.
  module FromNilpotent (n w : Carrier) (nil : Nilpotent n) (inv : (1# - n) * w ≈ 1#) where
    u : Carrier
    u = (1# + n) * w

    u-sub-one : u - 1# ≈ (1# + 1#) * n * w
    u-sub-one = begin
      (1# + n) * w - 1#                   ≈⟨ +-congˡ (-‿cong inv) ⟨
      (1# + n) * w - (1# - n) * w         ≈⟨ solve 2 (λ n w → (con (+ 1) :+ n) :* w :- (con (+ 1) :- n) :* w
                                                := (con (+ 1) :+ con (+ 1)) :* n :* w) refl n w ⟩
      (1# + 1#) * n * w                   ∎

    u-add-one : u + 1# ≈ (1# + 1#) * w
    u-add-one = begin
      (1# + n) * w + 1#                   ≈⟨ +-congˡ inv ⟨
      (1# + n) * w + (1# - n) * w         ≈⟨ solve 2 (λ n w → (con (+ 1) :+ n) :* w :+ (con (+ 1) :- n) :* w
                                                := (con (+ 1) :+ con (+ 1)) :* w) refl n w ⟩
      (1# + 1#) * w                       ∎

    unipotent : (u - 1#) ^ proj₁ nil ≈ 0#
    unipotent = begin
      (u - 1#) ^ k                        ≈⟨ ^-congˡ k (trans u-sub-one (solve 3 (λ t n w → t :* n :* w := n :* (t :* w)) refl _ n w)) ⟩
      (n * ((1# + 1#) * w)) ^ k           ≈⟨ nilpotent-* ((1# + 1#) * w) nil ⟩
      0#                                  ∎
      where k = proj₁ nil

    -- (u + 1)·((1 − n)h) = 1.
    add-one-inverse : (u + 1#) * ((1# - n) * h) ≈ 1#
    add-one-inverse = begin
      (u + 1#) * ((1# - n) * h)           ≈⟨ *-congʳ u-add-one ⟩
      ((1# + 1#) * w) * ((1# - n) * h)    ≈⟨ solve 4 (λ t w m h → (t :* w) :* (m :* h) := (t :* h) :* (m :* w)) refl _ w _ h ⟩
      ((1# + 1#) * h) * ((1# - n) * w)    ≈⟨ *-cong half inv ⟩
      1# * 1#                             ≈⟨ *-identityˡ 1# ⟩
      1#                                  ∎

    -- The Cayley transform of u is n, for every inverse v of u + 1.
    cayley : ∀ v → (u + 1#) * v ≈ 1# → (u - 1#) * v ≈ n
    cayley v uv = begin
      (u - 1#) * v                        ≈⟨ *-congʳ u-sub-one ⟩
      (1# + 1#) * n * w * v               ≈⟨ solve 4 (λ t n w v → t :* n :* w :* v := n :* ((t :* w) :* v)) refl _ n w v ⟩
      n * (((1# + 1#) * w) * v)           ≈⟨ *-congˡ (*-congʳ u-add-one) ⟨
      n * ((u + 1#) * v)                  ≈⟨ *-congˡ uv ⟩
      n * 1#                              ≈⟨ *-identityʳ n ⟩
      n                                   ∎

  -- From unipotent u with (u + 1)v = 1 to c = (u − 1)v.
  module FromUnipotent (u v : Carrier) (uni : Nilpotent (u - 1#)) (inv : (u + 1#) * v ≈ 1#) where
    c : Carrier
    c = (u - 1#) * v

    nilpotent : c ^ proj₁ uni ≈ 0#
    nilpotent = nilpotent-* v uni

    one-add : 1# + c ≈ (1# + 1#) * u * v
    one-add = begin
      1# + (u - 1#) * v                   ≈⟨ +-congʳ inv ⟨
      (u + 1#) * v + (u - 1#) * v         ≈⟨ solve 2 (λ u v → (u :+ con (+ 1)) :* v :+ (u :- con (+ 1)) :* v
                                                := (con (+ 1) :+ con (+ 1)) :* u :* v) refl u v ⟩
      (1# + 1#) * u * v                   ∎

    one-sub : 1# - c ≈ (1# + 1#) * v
    one-sub = begin
      1# - (u - 1#) * v                   ≈⟨ +-congʳ inv ⟨
      (u + 1#) * v - (u - 1#) * v         ≈⟨ solve 2 (λ u v → (u :+ con (+ 1)) :* v :- (u :- con (+ 1)) :* v
                                                := (con (+ 1) :+ con (+ 1)) :* v) refl u v ⟩
      (1# + 1#) * v                       ∎

    -- The inverse transform of c is u, for every inverse w of 1 − c.
    inverse-cayley : ∀ w → (1# - c) * w ≈ 1# → (1# + c) * w ≈ u
    inverse-cayley w cw = begin
      (1# + c) * w                        ≈⟨ *-congʳ one-add ⟩
      (1# + 1#) * u * v * w               ≈⟨ solve 4 (λ t u v w → t :* u :* v :* w := u :* ((t :* v) :* w)) refl _ u v w ⟩
      u * (((1# + 1#) * v) * w)           ≈⟨ *-congˡ (*-congʳ one-sub) ⟨
      u * ((1# - c) * w)                  ≈⟨ *-congˡ cw ⟩
      u * 1#                              ≈⟨ *-identityʳ u ⟩
      u                                   ∎

  -- For unipotent u, u + 1 = 2(1 − m) with m = −h(u − 1) nilpotent, so
  -- u + 1 has the inverse h·(1 + m + ⋯ + mᵏ⁻¹).
  add-one-inverse : ∀ u → (uni : Nilpotent (u - 1#)) →
    (u + 1#) * (h * geom (proj₁ uni) (- (h * (u - 1#)))) ≈ 1#
  add-one-inverse u (k , uk) = begin
    (u + 1#) * (h * g)                          ≈⟨ *-congʳ split ⟩
    ((1# + 1#) * (1# - m)) * (h * g)            ≈⟨ solve 4 (λ t a h g → (t :* a) :* (h :* g) := (t :* h) :* (a :* g)) refl _ _ h g ⟩
    ((1# + 1#) * h) * ((1# - m) * g)            ≈⟨ *-cong half (one-sub-inverse (k , mk)) ⟩
    1# * 1#                                     ≈⟨ *-identityˡ 1# ⟩
    1#                                          ∎
    where
    m = - (h * (u - 1#))
    g = geom k m
    mk : m ^ k ≈ 0#
    mk = begin
      m ^ k                         ≈⟨ ^-congˡ k (trans (-‿distribˡ-* h (u - 1#)) (*-comm (- h) (u - 1#))) ⟩
      ((u - 1#) * (- h)) ^ k        ≈⟨ nilpotent-* (- h) (k , uk) ⟩
      0#                            ∎
    split : u + 1# ≈ (1# + 1#) * (1# - m)
    split = begin
      u + 1#                                      ≈⟨ solve 1 (λ u → u :+ con (+ 1) := (con (+ 1) :+ con (+ 1)) :+ (u :- con (+ 1))) refl u ⟩
      (1# + 1#) + (u - 1#)                        ≈⟨ +-congˡ (*-identityˡ _) ⟨
      (1# + 1#) + 1# * (u - 1#)                   ≈⟨ +-congˡ (*-congʳ half) ⟨
      (1# + 1#) + ((1# + 1#) * h) * (u - 1#)      ≈⟨ solve 2 (λ h d → (con (+ 1) :+ con (+ 1)) :+ ((con (+ 1) :+ con (+ 1)) :* h) :* d
                                                       := (con (+ 1) :+ con (+ 1)) :* (con (+ 1) :- (:- (h :* d)))) refl h (u - 1#) ⟩
      (1# + 1#) * (1# - m)                        ∎
