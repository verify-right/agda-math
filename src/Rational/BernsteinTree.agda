{-# OPTIONS --safe --without-K #-}
-- Certified subdivision trees for Bernstein bounds.
--
-- A tree over [lo, hi] is a Bernstein coefficient vector (leaf) or a split
-- point m with trees over [lo, m] and [m, hi]. `Valid` asks, at every leaf
-- over [l, h], for l < h, a checked certificate (`Rational.Bernstein`) and
-- all coefficients ≤ M; `valid?` decides it.
-- `sound`: a valid tree gives P(r) ≤ M for every r ∈ [lo, hi].
-- Coverage: at a split, r ≤ m or m ≤ r (`ℚ.≤-total`), so r lies in one of
-- the two closed subintervals; m need not lie in [lo, hi].
-- Leaf: r = l + (h − l)·t with t = (r − l)/(h − l) ∈ [0, 1] (`affine`).
-- Lower bounds follow by applying the tree to −P.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Rational.Base using (ℚ)
open import Data.Vec.Base using (Vec)
module Rational.BernsteinTree {d : ℕ} (c : Vec ℚ (suc d)) (M : ℚ) where

open import Data.Rational.Base as ℚ using (0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; -_; _-_; 1/_; positive; nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Relation.Unary.All as All using (All)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality
import Algebra.Bundles
open import Rational.Bernstein using (Certifies; certifies?; upper)
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) as V

data Tree : ℚ → ℚ → Set where
  leaf  : ∀ {lo hi} → Vec ℚ (suc d) → Tree lo hi
  split : ∀ {lo hi} m → Tree lo m → Tree m hi → Tree lo hi

Valid : ∀ {lo hi} → Tree lo hi → Set
Valid {lo} {hi} (leaf b) = lo < hi × Certifies lo hi c b × All (_≤ M) b
Valid (split m l r) = Valid l × Valid r

valid? : ∀ {lo hi} (T : Tree lo hi) → Dec (Valid T)
valid? {lo} {hi} (leaf b) = (lo ℚP.<? hi) ×? (certifies? lo hi c b ×? All.all? (ℚP._≤? M) b)
valid? (split m l r) = valid? l ×? valid? r

private
  sub-mono : ∀ {x y} z → x ≤ y → x - z ≤ y - z
  sub-mono z = ℚP.+-monoˡ-≤ (- z)

  sub-self : ∀ z → z - z ≡ 0ℚ
  sub-self = ℚP.+-inverseʳ

  add-sub : ∀ lo r → lo + (r - lo) ≡ r
  add-sub lo r = trans (ℚP.+-comm lo (r - lo)) (trans (ℚP.+-assoc r (- lo) lo)
    (trans (cong (r +_) (ℚP.+-inverseˡ lo)) (ℚP.+-identityʳ r)))

-- Every r ∈ [lo, hi] with lo < hi is lo + (hi − lo)·t for some t ∈ [0, 1].
affine : ∀ {lo hi r} → lo < hi → lo ≤ r → r ≤ hi →
  Σ ℚ λ t → 0ℚ ≤ t × t ≤ 1ℚ × lo + (hi - lo) * t ≡ r
affine {lo} {hi} {r} lo<hi lo≤r r≤hi = t , t≥0 , t≤1 , eq
  where
  w = hi - lo
  w>0 : 0ℚ < w
  w>0 = subst (_< w) (sub-self lo) (ℚP.+-mono-<-≤ lo<hi (ℚP.≤-refl { - lo}))
  instance
    w-pos = positive w>0
    w-nz = ℚP.pos⇒nonZero w
    iw-pos = ℚP.1/pos⇒pos w
    iw-nn = ℚP.pos⇒nonNeg (1/ w)
    u-nn = nonNegative (subst (_≤ r - lo) (sub-self lo) (sub-mono lo lo≤r))
  t = (r - lo) * 1/ w
  t≥0 : 0ℚ ≤ t
  t≥0 = ℚP.nonNegative⁻¹ t {{ℚP.nonNeg*nonNeg⇒nonNeg (r - lo) (1/ w)}}
  t≤1 : t ≤ 1ℚ
  t≤1 = subst (t ≤_) (ℚP.*-inverseʳ w) (ℚP.*-monoʳ-≤-nonNeg (1/ w) (sub-mono lo r≤hi))
  eq : lo + w * t ≡ r
  eq = trans (cong (lo +_) (trans (cong (w *_) (ℚP.*-comm (r - lo) (1/ w)))
         (trans (sym (ℚP.*-assoc w (1/ w) (r - lo))) (trans (cong (_* (r - lo)) (ℚP.*-inverseʳ w)) (ℚP.*-identityˡ (r - lo))))))
       (add-sub lo r)

sound : ∀ {lo hi} (T : Tree lo hi) → Valid T → ∀ r → lo ≤ r → r ≤ hi → V.eval c r ≤ M
sound {lo} {hi} (leaf b) (lo<hi , cert , bounds) r lo≤r r≤hi with affine lo<hi lo≤r r≤hi
... | t , t≥0 , t≤1 , eq = subst (λ x → V.eval c x ≤ M) eq (upper lo hi c b cert bounds t≥0 t≤1)
sound (split m l rt) (vl , vr) r lo≤r r≤hi with ℚP.≤-total r m
... | inj₁ r≤m = sound l vl r lo≤r r≤m
... | inj₂ m≤r = sound rt vr r m≤r r≤hi
