{-# OPTIONS --safe --without-K #-}
-- Gauss's lemma for a prime ideal, with explicit indices.
--
-- Let P be a prime ideal of a commutative ring R (`PrimeIdeal`), and let
-- f, g : ℕ → R be coefficient sequences with product coefficients
--   (fg)(n) = Σ_{i ≤ n} f(i)·g(n − i)                      (`convolution`).
-- If f(i) ∈ P for i < a but f(a) ∉ P, and g(j) ∈ P for j < b but
-- g(b) ∉ P, then (fg)(a + b) ∉ P (`gauss-lemma`). Every term of
-- (fg)(a + b) other than f(a)g(b) has i < a or a + b − i < b, so lies in
-- P; were the sum in P, f(a)g(b) would be, contradicting primality.
-- Consequently P[X] is a prime ideal of R[X]. For R = ℤ and P = pℤ
-- this is Gauss's lemma (primitive · primitive = primitive mod p); it is
-- also the additivity of the Gauss valuation at radius 0.
-- Provenance: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/RingTheory/Polynomial/Basic.lean, `Ideal.isPrime_map_C_of_isPrime`
--   (constructive counterpart with the witness index a + b);
--   lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/NumberTheory/GaussValuation.lean,
--   `New.Selmer.gaussVal_mul` (related: valuations on ℤ̄_ℓ, any radius).
-- Reference: S. Lang, Algebra, revised 3rd ed., Springer GTM 211, 2002,
--   Chapter IV, §2, Theorem 2.1 (Gauss's lemma).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.GaussLemma {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.Nat.Properties as ℕP using ()
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-split)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:-_)

record PrimeIdeal (m : Level) : Set (c ⊔ ℓ ⊔ lsuc m) where
  field
    _∈P : Carrier → Set m
    ∈-cong : ∀ {x y} → x ≈ y → x ∈P → y ∈P
    zero∈ : 0# ∈P
    +∈ : ∀ {x y} → x ∈P → y ∈P → (x + y) ∈P
    -∈ : ∀ {x} → x ∈P → (- x) ∈P
    *∈ : ∀ x {y} → y ∈P → (x * y) ∈P
    prime : ∀ {x y} → (x * y) ∈P → x ∈P ⊎ y ∈P

convolution : (ℕ → Carrier) → (ℕ → Carrier) → ℕ → Carrier
convolution f g n = sum (suc n) (λ i → f i * g (n ℕ.∸ i))

module _ {m} (𝔭 : PrimeIdeal m) where
  open PrimeIdeal 𝔭

  -- A sum whose terms lie in P lies in P.
  sum∈ : ∀ n (h : ℕ → Carrier) → (∀ j → j < n → h j ∈P) → sum n h ∈P
  sum∈ zero h _ = zero∈
  sum∈ (suc n) h t = +∈ (t 0 (s≤s z≤n)) (sum∈ n (λ j → h (suc j)) (λ j j<n → t (suc j) (s≤s j<n)))

  private
    drop : ∀ b j → j < b → b ℕ.∸ suc j < b
    drop (suc b′) j _ = s≤s (ℕP.m∸n≤m b′ j)

  gauss-lemma : ∀ f g a b → (∀ i → i < a → f i ∈P) → ¬ f a ∈P → (∀ j → j < b → g j ∈P) → ¬ g b ∈P →
    ¬ convolution f g (a ℕ.+ b) ∈P
  gauss-lemma f g a b fP fa gP gb inP = [ fa , gb ]′ (prime (∈-cong isolate (+∈ (+∈ inP (-∈ left)) (-∈ right))))
    where
    T : ℕ → Carrier
    T i = f i * g ((a ℕ.+ b) ℕ.∸ i)
    X = sum a T
    Y = sum b (λ j → T (a ℕ.+ suc j))

    left : X ∈P
    left = sum∈ a T (λ i i<a → ∈-cong (*-comm _ _) (*∈ _ (fP i i<a)))

    small : ∀ j → j < b → (a ℕ.+ b) ℕ.∸ (a ℕ.+ suc j) < b
    small j j<b = P.subst (_< b) (P.sym (ℕP.[m+n]∸[m+o]≡n∸o a b (suc j))) (drop b j j<b)

    right : Y ∈P
    right = sum∈ b (λ j → T (a ℕ.+ suc j)) (λ j j<b → *∈ _ (gP _ (small j j<b)))

    centre : T a ≈ f a * g b
    centre = reflexive (P.cong (λ k → f a * g k) (ℕP.m+n∸m≡n a b))

    -- (fg)(a + b) = X + (T a + Y), splitting the range at a.
    expand : convolution f g (a ℕ.+ b) ≈ X + (T a + Y)
    expand = trans (reflexive (P.cong (λ n → sum n T) (P.sym (ℕP.+-suc a b))))
      (trans (sum-split a (suc b) T) (+-congˡ (+-congʳ (reflexive (P.cong T (ℕP.+-identityʳ a))))))

    isolate : convolution f g (a ℕ.+ b) + - X + - Y ≈ f a * g b
    isolate = trans (+-congʳ (+-congʳ expand))
      (trans (solve 3 (λ x t y → (x :+ (t :+ y)) :- x :- y := t) refl X (T a) Y) centre)
