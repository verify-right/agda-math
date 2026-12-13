{-# OPTIONS --safe --without-K #-}
-- Every element x of a finite field with q elements satisfies x^q = x
-- (`frobenius`).
--
-- The carrier is Fin q with a commutative ring structure with inverses and
-- 0 ≠ 1. Let P be the product of all nonzero elements. For x ≠ 0, the map
-- a ↦ x·a permutes Fin q and fixes 0, so it permutes the nonzero elements,
-- and the product of x·a over nonzero a equals P. That product is also
-- x^(q−1)·P. P ≠ 0, so x^(q−1) = 1 and x^q = x. For x = 0, q ≥ 1 gives
-- 0^q = 0. Products over Fin q avoid counting the nonzero elements: with
-- g a = (a if a ≠ 0, 1 if a = 0), the identity g(x·a) = h(a)·g(a), where
-- h a = (x if a ≠ 0, 1 if a = 0), gives ∏ h = 1; then x^q = ∏ h · ∏ k with
-- k a = (1 if a ≠ 0, x if a = 0) and ∏ k = x.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Lemma 2.3; the argument is Lagrange's theorem for the group of units
--   specialised to multiplication by x. Mathlib: `FiniteField.pow_card`.
-- Permutation invariance of products: stdlib
--   `Algebra.Properties.CommutativeMonoid.Sum.sum-permute`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Algebra.FiniteField.Frobenius {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; suc)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation using (permutation)
open import Data.List.Base using (foldr; replicate)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (if_then_else_)
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
open ≡-Reasoning

Field : CommutativeRing _ _
Field = record { isCommutativeRing = isField }

open CommutativeRing Field using (_*_; 0#; 1#; *-assoc; *-comm; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; *-commutativeMonoid)
open import Algebra.Properties.CommutativeMonoid.Sum *-commutativeMonoid
  using (sum-permute; sum-replicate-zero; ∑-distrib-+; sum-cong-≋)
  renaming (sum to prod)

private
  integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 (begin
    a                ≡⟨ sym (*-identityʳ a) ⟩
    a * 1#           ≡⟨ cong (a *_) (sym (proj₂ (inverse b b≢0))) ⟩
    a * (b * b′)     ≡⟨ sym (*-assoc a b b′) ⟩
    (a * b) * b′     ≡⟨ cong (_* b′) ab≡0 ⟩
    0# * b′          ≡⟨ zeroˡ b′ ⟩
    0#               ∎)
    where b′ = proj₁ (inverse b b≢0)

  -- a · P = P with P ≠ 0 forces a = 1.
  cancel : ∀ {a p} → p ≢ 0# → a * p ≡ p → a ≡ 1#
  cancel {a} {p} p≢0 e = begin
    a                ≡⟨ sym (*-identityʳ a) ⟩
    a * 1#           ≡⟨ cong (a *_) (sym (proj₂ (inverse p p≢0))) ⟩
    a * (p * p′)     ≡⟨ sym (*-assoc a p p′) ⟩
    (a * p) * p′     ≡⟨ cong (_* p′) e ⟩
    p * p′           ≡⟨ proj₂ (inverse p p≢0) ⟩
    1#               ∎
    where p′ = proj₁ (inverse p p≢0)

  prod-nonzero : ∀ n (f : Fin n → Fin q) → (∀ i → f i ≢ 0#) → prod f ≢ 0#
  prod-nonzero zero f nz = 1≢0
  prod-nonzero (suc n) f nz = integral (nz F.zero) (prod-nonzero n (f ∘ F.suc) (nz ∘ F.suc))

  -- ∏ₐ (x if a = c, else 1) = x.
  single : ∀ x n (c : Fin n) → prod {n} (λ a → if does (a ≟ c) then x else 1#) ≡ x
  single x (suc n) F.zero = trans (cong (x *_) (sum-replicate-zero n)) (*-identityʳ x)
  single x (suc n) (F.suc c) = trans (*-identityˡ _) (single x n c)

  -- ∏ over Fin n of a constant is the n-fold product.
  constant : ∀ x n → prod {n} (λ _ → x) ≡ foldr _*_ 1# (replicate n x)
  constant x zero = refl
  constant x (suc n) = cong (x *_) (constant x n)

  zero-power : ∀ n → Fin n → foldr _*_ 1# (replicate n 0#) ≡ 0#
  zero-power (suc n) _ = zeroˡ _

-- Gauge functions: g replaces 0 by 1; h and k split the constant x.
g : Fin q → Fin q
g a = if does (a ≟ 0#) then 1# else a

module Nonzero (x : Fin q) (x≢0 : x ≢ 0#) where
  private
    x′ = proj₁ (inverse x x≢0)
    xx′ = proj₂ (inverse x x≢0)

    back : ∀ a → x′ * (x * a) ≡ a
    back a = trans (sym (*-assoc x′ x a)) (trans (cong (_* a) (trans (*-comm x′ x) xx′)) (*-identityˡ a))

    forth : ∀ a → x * (x′ * a) ≡ a
    forth a = trans (sym (*-assoc x x′ a)) (trans (cong (_* a) xx′) (*-identityˡ a))

  h k : Fin q → Fin q
  h a = if does (a ≟ 0#) then 1# else x
  k a = if does (a ≟ 0#) then x else 1#

  g-scale : ∀ a → g (x * a) ≡ h a * g a
  g-scale a = go (a ≟ 0#) (x * a ≟ 0#)
    where
    go : (d : Dec (a ≡ 0#)) (d′ : Dec (x * a ≡ 0#)) →
      (if does d′ then 1# else x * a) ≡ (if does d then 1# else x) * (if does d then 1# else a)
    go (yes _) (yes _) = sym (*-identityˡ 1#)
    go (yes refl) (no ne) = Data.Empty.⊥-elim (ne (zeroʳ x))
      where import Data.Empty
    go (no a≢0) (yes e) = Data.Empty.⊥-elim (integral x≢0 a≢0 e)
      where import Data.Empty
    go (no _) (no _) = refl

  hk : ∀ a → h a * k a ≡ x
  hk a with a ≟ 0#
  ... | yes _ = *-identityˡ x
  ... | no _ = *-identityʳ x

  g-nonzero : ∀ a → g a ≢ 0#
  g-nonzero a with a ≟ 0#
  ... | yes _ = 1≢0
  ... | no ne = ne

  prod-h : prod h ≡ 1#
  prod-h = cancel (prod-nonzero q g g-nonzero) (begin
    prod h * prod g             ≡⟨ sym (∑-distrib-+ h g) ⟩
    prod (λ a → h a * g a)      ≡⟨ sym (sum-cong-≋ {q} g-scale) ⟩
    prod (λ a → g (x * a))      ≡⟨ sym (sum-permute g (permutation (x *_) (x′ *_) forth back)) ⟩
    prod g                      ∎)

  power : foldr _*_ 1# (replicate q x) ≡ x
  power = begin
    foldr _*_ 1# (replicate q x)   ≡⟨ sym (constant x q) ⟩
    prod {q} (λ _ → x)              ≡⟨ sum-cong-≋ {q} (λ a → sym (hk a)) ⟩
    prod (λ a → h a * k a)          ≡⟨ ∑-distrib-+ h k ⟩
    prod h * prod k                 ≡⟨ cong₂ _*_ prod-h (single x q 0#) ⟩
    1# * x                          ≡⟨ *-identityˡ x ⟩
    x                               ∎

frobenius : ∀ x → foldr _⊗_ 𝟙 (replicate q x) ≡ x
frobenius x with x ≟ 0#
... | yes refl = zero-power q x
... | no x≢0 = Nonzero.power x x≢0
