{-# OPTIONS --safe --without-K #-}
-- Equality case of the convolution collision bound over ℚ.
--
-- In the setting of `Algebra.ConvolutionCollision` over ℚ (q ≥ 0, Σ q = 1):
-- if C(p * q) = C(p), then p is invariant under every difference of two
-- points of supp q:
--   q(y) > 0, q(y′) > 0  ⇒  p(z ⊖ y) = p(z ⊖ y′) for all z   (`equality`).
-- Proof: the left side of `collision-gap` vanishes, so a sum of
-- nonnegative terms q(y)q(y′)·Σ_z (p(z ⊖ y) − p(z ⊖ y′))² is 0; each term
-- is 0 (`sum-zero`), q(y)q(y′) ≠ 0 cancels, and a sum of squares is 0
-- only if every square is 0.
-- The converse also holds (every term of the gap vanishes). For q = p,
-- p is uniform on its support (`self-uniform`) and the support is closed
-- under x + y − y′ (`support-affine`), i.e. it is a coset of a subgroup.
-- Source: pfr 33488bf, PFR/HundredPercent.lean (zero Ruzsa distance and
-- coset-uniform laws); collision counterpart of the first step.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Rational.Base using (ℚ)
import Algebra.Properties.Semiring.Sum as Sum
import Data.Rational.Properties as ℚP
import Algebra.Bundles
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.ConvolutionCollisionEquality {N : ℕ} (_⊖_ : Fin N → Fin N → Fin N)
  (shift : ∀ y (f : Fin N → ℚ) →
     Sum.sum (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) (λ z → f (z ⊖ y))
       ≡ Sum.sum (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) f) where

open import Data.Nat.Base using (zero; suc)
import Data.Fin.Base as F
open import Data.Rational.Base using (0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; _-_; 1/_; ≢-nonZero; >-nonZero)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) using (sum)
open import Algebra.ConvolutionCollision ℚP.+-*-commutativeRing ordered square-nonneg _⊖_ shift
  using (collision; conv; collision-gap)

private
  -- a ≥ 0, b ≥ 0, a + b = 0 ⇒ a = 0 and b = 0
  split-zero : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → a + b ≡ 0ℚ → a ≡ 0ℚ
  split-zero {a} {b} a≥0 b≥0 eq = ℚP.≤-antisym
    (subst (a ≤_) eq (subst (_≤ a + b) (ℚP.+-identityʳ a) (ℚP.+-monoʳ-≤ a b≥0))) a≥0

  sum-nonneg : ∀ {n} {f : Fin n → ℚ} → (∀ i → 0ℚ ≤ f i) → 0ℚ ≤ sum f
  sum-nonneg {zero} h = ℚP.≤-refl
  sum-nonneg {suc n} h = ℚP.+-mono-≤ (h F.zero) (sum-nonneg (λ i → h (F.suc i)))

  -- A vanishing sum of nonnegative terms has vanishing terms.
  sum-zero : ∀ {n} (f : Fin n → ℚ) → (∀ i → 0ℚ ≤ f i) → sum f ≡ 0ℚ → ∀ i → f i ≡ 0ℚ
  sum-zero {suc n} f h eq F.zero = split-zero (h F.zero) (sum-nonneg (λ i → h (F.suc i))) eq
  sum-zero {suc n} f h eq (F.suc i) = sum-zero (λ j → f (F.suc j)) (λ j → h (F.suc j))
    (split-zero (sum-nonneg (λ j → h (F.suc j))) (h F.zero) (trans (ℚP.+-comm _ (f F.zero)) eq)) i

  -- u ≠ 0, u·s = 0 ⇒ s = 0
  cancel : ∀ u s → u ≢ 0ℚ → u * s ≡ 0ℚ → s ≡ 0ℚ
  cancel u s u≢0 eq = let instance _ = ≢-nonZero u≢0 in begin
    s                   ≡⟨ sym (ℚP.*-identityˡ s) ⟩
    1ℚ * s              ≡⟨ cong (_* s) (sym (ℚP.*-inverseˡ u)) ⟩
    (1/ u * u) * s      ≡⟨ ℚP.*-assoc (1/ u) u s ⟩
    1/ u * (u * s)      ≡⟨ cong (1/ u *_) eq ⟩
    1/ u * 0ℚ           ≡⟨ ℚP.*-zeroʳ (1/ u) ⟩
    0ℚ ∎
    where open ≡-Reasoning

  square-zero : ∀ x → x * x ≡ 0ℚ → x ≡ 0ℚ
  square-zero x eq with x ℚP.≟ 0ℚ
  ... | yes x≡0 = x≡0
  ... | no x≢0 = cancel x x x≢0 eq

  diff-zero : ∀ a b → a - b ≡ 0ℚ → a ≡ b
  diff-zero a b eq = trans (sym (ℚP.+-identityʳ a)) (trans (cong (a +_) (sym (ℚP.+-inverseˡ b)))
    (trans (sym (ℚP.+-assoc a (Data.Rational.Base.-_ b) b)) (trans (cong (_+ b) eq) (ℚP.+-identityˡ b))))
    where import Data.Rational.Base

  pos≢0 : ∀ {u} → 0ℚ < u → u ≢ 0ℚ
  pos≢0 u>0 refl = ℚP.<-irrefl refl u>0

  mul-pos : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  mul-pos {a} {b} a>0 b>0 = let instance _ = ℚ.positive a>0; _ = ℚ.positive b>0 in
    ℚP.positive⁻¹ (a * b) {{ℚP.pos*pos⇒pos a b}}
    where import Data.Rational.Base as ℚ

equality : ∀ (p q : Fin N → ℚ) (q-total : sum q ≡ 1ℚ) → (∀ y → 0ℚ ≤ q y) →
  collision (conv p q) ≡ collision p →
  ∀ y y′ → 0ℚ < q y → 0ℚ < q y′ → ∀ z → p (z ⊖ y) ≡ p (z ⊖ y′)
equality p q q-total q≥0 same y y′ qy qy′ z =
  diff-zero _ _ (square-zero _ (sum-zero sq sq≥0 (cancel (q y * q y′) _ (pos≢0 (mul-pos qy qy′)) term) z))
  where
  sq : Fin N → ℚ
  sq z = (p (z ⊖ y) - p (z ⊖ y′)) * (p (z ⊖ y) - p (z ⊖ y′))
  sq≥0 : ∀ z → 0ℚ ≤ sq z
  sq≥0 z = square-nonneg (p (z ⊖ y) - p (z ⊖ y′))
  T : Fin N → Fin N → ℚ
  T a b = q a * q b * sum (λ z → (p (z ⊖ a) - p (z ⊖ b)) * (p (z ⊖ a) - p (z ⊖ b)))
  T≥0 : ∀ a b → 0ℚ ≤ T a b
  T≥0 a b = ℚP.≤-trans (ℚP.≤-reflexive (sym (ℚP.*-zeroʳ (q a * q b))))
    (ℚP.*-monoˡ-≤-nonNeg (q a * q b) {{ℚP.nonNeg*nonNeg⇒nonNeg (q a) {{ℚ.nonNegative (q≥0 a)}} (q b) {{ℚ.nonNegative (q≥0 b)}}}}
      (sum-nonneg (λ z → square-nonneg (p (z ⊖ a) - p (z ⊖ b)))))
    where import Data.Rational.Base as ℚ
  total : sum (λ a → sum (λ b → T a b)) ≡ 0ℚ
  total = trans (sym (collision-gap p q q-total))
    (trans (cong (λ c → (collision p + collision p) - (c + c)) same) (ℚP.+-inverseʳ (collision p + collision p)))
  term : q y * q y′ * sum sq ≡ 0ℚ
  term = sum-zero (T y) (T≥0 y) (sum-zero (λ a → sum (T a)) (λ a → sum-nonneg (T≥0 a)) total y) y′

-- Self-convolution: if C(p * p) = C(p), p is constant on its support,
-- i.e. uniform on supp p. (That supp p is a coset of a subgroup is not
-- derived here.) Needs an addition with (a ⊕ b) ⊖ b = a and (a ⊕ b) ⊖ a = b.
self-uniform : (_⊕_ : Fin N → Fin N → Fin N) →
  (∀ a b → (a ⊕ b) ⊖ b ≡ a) → (∀ a b → (a ⊕ b) ⊖ a ≡ b) →
  ∀ (p : Fin N → ℚ) → sum p ≡ 1ℚ → (∀ x → 0ℚ ≤ p x) → collision (conv p p) ≡ collision p →
  ∀ x x′ → 0ℚ < p x → 0ℚ < p x′ → p x ≡ p x′
self-uniform _⊕_ cancelʳ cancelˡ p total p≥0 same x x′ px px′ =
  trans (cong p (sym (cancelʳ x x′)))
    (trans (equality p p total p≥0 same x′ x px′ px (x ⊕ x′)) (cong p (cancelˡ x x′)))

-- The support is closed under x + y − y′; a nonempty subset with this
-- closure is a coset of the subgroup supp p − supp p.
support-affine : (_⊕_ : Fin N → Fin N → Fin N) → (∀ a b → (a ⊕ b) ⊖ b ≡ a) →
  ∀ (p : Fin N → ℚ) → sum p ≡ 1ℚ → (∀ x → 0ℚ ≤ p x) → collision (conv p p) ≡ collision p →
  ∀ x y y′ → 0ℚ < p x → 0ℚ < p y → 0ℚ < p y′ → 0ℚ < p ((x ⊕ y) ⊖ y′)
support-affine _⊕_ cancelʳ p total p≥0 same x y y′ px py py′ =
  subst (0ℚ <_) (trans (cong p (sym (cancelʳ x y))) (equality p p total p≥0 same y y′ py py′ (x ⊕ y))) px
