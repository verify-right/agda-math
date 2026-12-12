{-# OPTIONS --safe --without-K #-}
-- Frobenius–Witt (p-)derivations: consequences of the product rule.
--
-- For a commutative ring A, an A-module M and p = p₋₁ + 1, a
-- Frobenius–Witt derivation w : A → M satisfies (Saito's convention)
--   w(a + b) = w(a) + w(b) − P_p(a, b)·w(p),   w(ab) = bᵖ·w(a) + aᵖ·w(b),
-- with P_p(X, Y) = ((X + Y)ᵖ − Xᵖ − Yᵖ)/p. The results below use only the
-- product rule (`ProductRule`):
--   w(1) = 0 (`w-one`), w(0) = 0 (`w-zero`),
--   w(aⁿ⁺¹) = (n + 1)·a^(p·n)·w(a)                          (`w-power`).
-- With the sum rule for a carry polynomial P (a parameter; Saito's P_p, built in `Algebra.SaitoCarry`,
-- satisfies p·P_p(a,b) = (a+b)ᵖ − aᵖ − bᵖ), the values on integers are
--   w(n) = −(Σ_{i<n} P(1, i))·w(p)                     (`SumRule.w-integer`),
-- which is w(n) = ((n − nᵖ)/p)·w(p) for P = P_p, without dividing by p.
-- If moreover P(hx, hy) = hᵖ·P(x, y), computing w(n·a) by the sum rule
-- (`Torsion.w-multiple`) and by the product rule gives
--   n·w(a) = nᵖ·w(a)                                    (`Torsion.torsion`),
-- Saito's (n − nᵖ)·w(a) = 0; for n = p, p·w(a) = pᵖ·w(a).
-- If 1 − p^(p−1) is a unit (true in every ℤ_(p)-algebra), then
-- p·w(a) = 0                                           (`Torsion.p-torsion`).
-- Not formalized: the factorization through A/p².
-- Reference: K. Saito, "Frobenius–Witt differentials" (arXiv:2203.04787),
-- Definition 1.1 and Lemma 1.2; Dupuy–Katz–Rabinoff–Zureick-Brown,
-- "Total p-differentials on schemes over Z/p²" (use C_p = −P_p).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (Module)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
module Algebra.FrobeniusWitt {r ℓr m ℓm} (A : CommutativeRing r ℓr) (M : Module A m ℓm) (p₋₁ : ℕ) where

open CommutativeRing A
open Module M
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Definitions.RawSemiring (Algebra.Bundles.Semiring.rawSemiring semiring) using (_^_)
import Algebra.Bundles
open import Algebra.Properties.Semiring.Exp semiring using (^-congʳ; ^-assocʳ; ^-homo-*)
open import Algebra.Properties.Monoid.Mult *-monoid using () renaming (×-idem to ^-idem)
open import Algebra.Properties.Monoid.Mult +ᴹ-monoid using (_×_)
open import Relation.Binary.Reasoning.Setoid ≈ᴹ-setoid

p : ℕ
p = suc p₋₁

module _ (w : Carrier → Carrierᴹ) (w-cong : ∀ {a b} → a ≈ b → w a ≈ᴹ w b)
  (w-* : ∀ a b → w (a * b) ≈ᴹ (b ^ p) *ₗ w a +ᴹ (a ^ p) *ₗ w b) where

  private
    -- x = x + x forces x = 0 in an abelian group.
    cancel : ∀ x → x ≈ᴹ x +ᴹ x → x ≈ᴹ 0ᴹ
    cancel x e = begin
      x ≈⟨ ≈ᴹ-sym (+ᴹ-identityʳ x) ⟩
      x +ᴹ 0ᴹ ≈⟨ +ᴹ-congˡ (≈ᴹ-sym (-ᴹ‿inverseʳ x)) ⟩
      x +ᴹ (x +ᴹ -ᴹ x) ≈⟨ ≈ᴹ-sym (+ᴹ-assoc x x (-ᴹ x)) ⟩
      (x +ᴹ x) +ᴹ -ᴹ x ≈⟨ +ᴹ-congʳ (≈ᴹ-sym e) ⟩
      x +ᴹ -ᴹ x ≈⟨ -ᴹ‿inverseʳ x ⟩
      0ᴹ ∎

    one^p : 1# ^ p ≈ 1#
    one^p = ^-idem (*-identityˡ 1#) p

    zero^p : 0# ^ p ≈ 0#
    zero^p = zeroˡ (0# ^ p₋₁)

  w-one : w 1# ≈ᴹ 0ᴹ
  w-one = cancel (w 1#) (begin
    w 1# ≈⟨ w-cong (sym (*-identityˡ 1#)) ⟩
    w (1# * 1#) ≈⟨ w-* 1# 1# ⟩
    (1# ^ p) *ₗ w 1# +ᴹ (1# ^ p) *ₗ w 1# ≈⟨ +ᴹ-cong (*ₗ-congʳ one^p) (*ₗ-congʳ one^p) ⟩
    1# *ₗ w 1# +ᴹ 1# *ₗ w 1# ≈⟨ +ᴹ-cong (*ₗ-identityˡ _) (*ₗ-identityˡ _) ⟩
    w 1# +ᴹ w 1# ∎)

  w-zero : w 0# ≈ᴹ 0ᴹ
  w-zero = begin
    w 0# ≈⟨ w-cong (sym (zeroˡ 0#)) ⟩
    w (0# * 0#) ≈⟨ w-* 0# 0# ⟩
    (0# ^ p) *ₗ w 0# +ᴹ (0# ^ p) *ₗ w 0# ≈⟨ +ᴹ-cong (*ₗ-congʳ zero^p) (*ₗ-congʳ zero^p) ⟩
    0# *ₗ w 0# +ᴹ 0# *ₗ w 0# ≈⟨ +ᴹ-cong (*ₗ-zeroˡ _) (*ₗ-zeroˡ _) ⟩
    0ᴹ +ᴹ 0ᴹ ≈⟨ +ᴹ-identityˡ 0ᴹ ⟩
    0ᴹ ∎

  private
    scale-× : ∀ s n x → s *ₗ (n × x) ≈ᴹ n × (s *ₗ x)
    scale-× s zero x = *ₗ-zeroʳ s
    scale-× s (suc n) x = ≈ᴹ-trans (*ₗ-distribˡ s x (n × x)) (+ᴹ-congˡ (scale-× s n x))

  w-power : ∀ a n → w (a ^ suc n) ≈ᴹ suc n × ((a ^ (p ℕ.* n)) *ₗ w a)
  w-power a zero = begin
    w (a * 1#) ≈⟨ w-cong (*-identityʳ a) ⟩
    w a ≈⟨ ≈ᴹ-sym (*ₗ-identityˡ (w a)) ⟩
    1# *ₗ w a ≈⟨ *ₗ-congʳ (^-congʳ a (P.sym (NP.*-zeroʳ p))) ⟩
    (a ^ (p ℕ.* 0)) *ₗ w a ≈⟨ ≈ᴹ-sym (+ᴹ-identityʳ _) ⟩
    1 × ((a ^ (p ℕ.* 0)) *ₗ w a) ∎
  w-power a (suc n) = begin
    w (a * a ^ suc n) ≈⟨ w-* a (a ^ suc n) ⟩
    ((a ^ suc n) ^ p) *ₗ w a +ᴹ (a ^ p) *ₗ w (a ^ suc n)
      ≈⟨ +ᴹ-cong (*ₗ-congʳ (trans (^-assocʳ a (suc n) p) (^-congʳ a (NP.*-comm (suc n) p))))
                 (*ₗ-congˡ (w-power a n)) ⟩
    X +ᴹ (a ^ p) *ₗ (suc n × ((a ^ (p ℕ.* n)) *ₗ w a))
      ≈⟨ +ᴹ-congˡ (≈ᴹ-trans (scale-× (a ^ p) (suc n) _) (×-congʳ′ (suc n) (≈ᴹ-sym (*ₗ-assoc (a ^ p) (a ^ (p ℕ.* n)) (w a))))) ⟩
    X +ᴹ suc n × ((a ^ p * a ^ (p ℕ.* n)) *ₗ w a)
      ≈⟨ +ᴹ-congˡ (×-congʳ′ (suc n) (*ₗ-congʳ (trans (sym (^-homo-* a p (p ℕ.* n))) (^-congʳ a (P.sym (NP.*-suc p n)))))) ⟩
    X +ᴹ suc n × X ∎
    where
    X = (a ^ (p ℕ.* suc n)) *ₗ w a
    ×-congʳ′ : ∀ k {x y} → x ≈ᴹ y → k × x ≈ᴹ k × y
    ×-congʳ′ zero e = ≈ᴹ-refl
    ×-congʳ′ (suc k) e = +ᴹ-cong e (×-congʳ′ k e)

------------------------------------------------------------------------
-- The sum rule and the values on integers.

open import Algebra.Properties.Monoid.Mult +-monoid using () renaming (_×_ to _·1×_)

-- The integer n as an element of A.
⟦_⟧ : ℕ → Carrier
⟦ n ⟧ = n ·1× 1#

module SumRule (P : Carrier → Carrier → Carrier) (w : Carrier → Carrierᴹ)
  (w-+ : ∀ a b → w (a + b) ≈ᴹ (w a +ᴹ w b) +ᴹ -ᴹ (P a b *ₗ w ⟦ p ⟧))
  (w-zero : w 0# ≈ᴹ 0ᴹ) (w-one : w 1# ≈ᴹ 0ᴹ) where

  open import Algebra.Properties.AbelianGroup +ᴹ-abelianGroup using (⁻¹-∙-comm; ε⁻¹≈ε)

  -- Σ_{i<n} P(1, i).
  carries : ℕ → Carrier
  carries zero = 0#
  carries (suc n) = P 1# ⟦ n ⟧ + carries n

  -- w(n) = −(Σ_{i<n} P(1, i))·w(p); for P = P_p the sum is (nᵖ − n)/p.
  w-integer : ∀ n → w ⟦ n ⟧ ≈ᴹ -ᴹ (carries n *ₗ w ⟦ p ⟧)
  w-integer zero = ≈ᴹ-trans w-zero (≈ᴹ-sym (≈ᴹ-trans (-ᴹ‿cong (*ₗ-zeroˡ _)) ε⁻¹≈ε))
  w-integer (suc n) = begin
    w (1# + ⟦ n ⟧) ≈⟨ w-+ 1# ⟦ n ⟧ ⟩
    (w 1# +ᴹ w ⟦ n ⟧) +ᴹ -ᴹ (P 1# ⟦ n ⟧ *ₗ wp) ≈⟨ +ᴹ-congʳ (+ᴹ-cong w-one (w-integer n)) ⟩
    (0ᴹ +ᴹ -ᴹ (carries n *ₗ wp)) +ᴹ -ᴹ (P 1# ⟦ n ⟧ *ₗ wp) ≈⟨ +ᴹ-congʳ (+ᴹ-identityˡ _) ⟩
    -ᴹ (carries n *ₗ wp) +ᴹ -ᴹ (P 1# ⟦ n ⟧ *ₗ wp) ≈⟨ ⁻¹-∙-comm _ _ ⟩
    -ᴹ (carries n *ₗ wp +ᴹ P 1# ⟦ n ⟧ *ₗ wp) ≈⟨ -ᴹ‿cong (≈ᴹ-trans (+ᴹ-comm _ _) (≈ᴹ-sym (*ₗ-distribʳ wp _ _))) ⟩
    -ᴹ ((P 1# ⟦ n ⟧ + carries n) *ₗ wp) ∎
    where wp = w ⟦ p ⟧

  -- With the product rule and homogeneity P(h·x, h·y) = hᵖ·P(x, y):
  module Torsion (w-* : ∀ a b → w (a * b) ≈ᴹ (b ^ p) *ₗ w a +ᴹ (a ^ p) *ₗ w b)
    (homogeneous : ∀ h x y → P (h * x) (h * y) ≈ (h ^ p) * P x y)
    (P-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → P x y ≈ P x′ y′)
    (w-cong : ∀ {a b} → a ≈ b → w a ≈ᴹ w b) where


    private
      wp = w ⟦ p ⟧
      neg-scale : ∀ s m → s *ₗ (-ᴹ m) ≈ᴹ -ᴹ (s *ₗ m)
      neg-scale s m = begin
        s *ₗ (-ᴹ m) ≈⟨ ≈ᴹ-sym (+ᴹ-identityʳ _) ⟩
        s *ₗ (-ᴹ m) +ᴹ 0ᴹ ≈⟨ +ᴹ-congˡ (≈ᴹ-sym (-ᴹ‿inverseʳ (s *ₗ m))) ⟩
        s *ₗ (-ᴹ m) +ᴹ (s *ₗ m +ᴹ -ᴹ (s *ₗ m)) ≈⟨ ≈ᴹ-sym (+ᴹ-assoc _ _ _) ⟩
        (s *ₗ (-ᴹ m) +ᴹ s *ₗ m) +ᴹ -ᴹ (s *ₗ m) ≈⟨ +ᴹ-congʳ (≈ᴹ-trans (≈ᴹ-sym (*ₗ-distribˡ s (-ᴹ m) m))
             (≈ᴹ-trans (*ₗ-congˡ (-ᴹ‿inverseˡ m)) (*ₗ-zeroʳ s))) ⟩
        0ᴹ +ᴹ -ᴹ (s *ₗ m) ≈⟨ +ᴹ-identityˡ _ ⟩
        -ᴹ (s *ₗ m) ∎

    -- w(n·a) = n·w(a) − aᵖ·(Σ_{i<n} P(1, i))·w(p), by the sum rule.
    w-multiple : ∀ n a → w (⟦ n ⟧ * a) ≈ᴹ (n × w a) +ᴹ -ᴹ (((a ^ p) * carries n) *ₗ wp)
    w-multiple zero a = begin
      w (0# * a) ≈⟨ ≈ᴹ-trans (w-cong (zeroˡ a)) w-zero ⟩
      0ᴹ ≈⟨ ≈ᴹ-sym (-ᴹ‿inverseʳ 0ᴹ) ⟩
      0ᴹ +ᴹ -ᴹ 0ᴹ ≈⟨ +ᴹ-congˡ (-ᴹ‿cong (≈ᴹ-sym (≈ᴹ-trans (*ₗ-congʳ (zeroʳ _)) (*ₗ-zeroˡ wp)))) ⟩
      0ᴹ +ᴹ -ᴹ (((a ^ p) * 0#) *ₗ wp) ∎
    w-multiple (suc n) a = begin
      w ((1# + ⟦ n ⟧) * a) ≈⟨ w-cong (trans (distribʳ a 1# ⟦ n ⟧) (+-cong (*-identityˡ a) refl)) ⟩
      w (a + ⟦ n ⟧ * a) ≈⟨ w-+ a (⟦ n ⟧ * a) ⟩
      (w a +ᴹ w (⟦ n ⟧ * a)) +ᴹ -ᴹ (P a (⟦ n ⟧ * a) *ₗ wp) ≈⟨ +ᴹ-cong (+ᴹ-congˡ (w-multiple n a)) (-ᴹ‿cong (*ₗ-congʳ carry)) ⟩
      (w a +ᴹ ((n × w a) +ᴹ -ᴹ C)) +ᴹ -ᴹ D ≈⟨ +ᴹ-congʳ (≈ᴹ-sym (+ᴹ-assoc _ _ _)) ⟩
      ((w a +ᴹ n × w a) +ᴹ -ᴹ C) +ᴹ -ᴹ D ≈⟨ +ᴹ-assoc _ _ _ ⟩
      (suc n × w a) +ᴹ (-ᴹ C +ᴹ -ᴹ D) ≈⟨ +ᴹ-congˡ (≈ᴹ-trans (⁻¹-∙-comm C D) (-ᴹ‿cong (≈ᴹ-trans (+ᴹ-comm C D) (≈ᴹ-sym (*ₗ-distribʳ wp _ _))))) ⟩
      (suc n × w a) +ᴹ -ᴹ (((a ^ p) * P 1# ⟦ n ⟧ + (a ^ p) * carries n) *ₗ wp)
        ≈⟨ +ᴹ-congˡ (-ᴹ‿cong (*ₗ-congʳ (sym (distribˡ (a ^ p) _ _)))) ⟩
      (suc n × w a) +ᴹ -ᴹ (((a ^ p) * carries (suc n)) *ₗ wp) ∎
      where
      C = ((a ^ p) * carries n) *ₗ wp
      D = ((a ^ p) * P 1# ⟦ n ⟧) *ₗ wp
      carry : P a (⟦ n ⟧ * a) ≈ (a ^ p) * P 1# ⟦ n ⟧
      carry = trans (P-cong (sym (*-identityʳ a)) (*-comm ⟦ n ⟧ a)) (homogeneous a 1# ⟦ n ⟧)

    -- n·w(a) = nᵖ·w(a), i.e. (n − nᵖ)·w(a) = 0.
    torsion : ∀ n a → n × w a ≈ᴹ (⟦ n ⟧ ^ p) *ₗ w a
    torsion n a = begin
      n × w a ≈⟨ ≈ᴹ-sym (≈ᴹ-trans (+ᴹ-assoc _ _ _) (≈ᴹ-trans (+ᴹ-congˡ (-ᴹ‿inverseˡ X)) (+ᴹ-identityʳ _))) ⟩
      (n × w a +ᴹ -ᴹ X) +ᴹ X ≈⟨ +ᴹ-congʳ (≈ᴹ-trans (≈ᴹ-sym (w-multiple n a)) by-product) ⟩
      (-ᴹ X +ᴹ Y) +ᴹ X ≈⟨ ≈ᴹ-trans (+ᴹ-congʳ (+ᴹ-comm _ _)) (+ᴹ-assoc _ _ _) ⟩
      Y +ᴹ (-ᴹ X +ᴹ X) ≈⟨ ≈ᴹ-trans (+ᴹ-congˡ (-ᴹ‿inverseˡ X)) (+ᴹ-identityʳ Y) ⟩
      Y ∎
      where
      X = ((a ^ p) * carries n) *ₗ wp
      Y = (⟦ n ⟧ ^ p) *ₗ w a
      by-product : w (⟦ n ⟧ * a) ≈ᴹ -ᴹ X +ᴹ Y
      by-product = begin
        w (⟦ n ⟧ * a) ≈⟨ w-* ⟦ n ⟧ a ⟩
        (a ^ p) *ₗ w ⟦ n ⟧ +ᴹ Y ≈⟨ +ᴹ-congʳ (*ₗ-congˡ (w-integer n)) ⟩
        (a ^ p) *ₗ (-ᴹ (carries n *ₗ wp)) +ᴹ Y ≈⟨ +ᴹ-congʳ (≈ᴹ-trans (neg-scale _ _) (-ᴹ‿cong (≈ᴹ-sym (*ₗ-assoc _ _ wp)))) ⟩
        -ᴹ X +ᴹ Y ∎

    private
      ×-scale : ∀ n m → n × m ≈ᴹ ⟦ n ⟧ *ₗ m
      ×-scale zero m = ≈ᴹ-sym (*ₗ-zeroˡ m)
      ×-scale (suc n) m = ≈ᴹ-trans (+ᴹ-cong (≈ᴹ-sym (*ₗ-identityˡ m)) (×-scale n m)) (≈ᴹ-sym (*ₗ-distribʳ m 1# ⟦ n ⟧))

    -- p·w(a) = 0 when 1 − p^(p−1) is a unit (e.g. in any ℤ_(p)-algebra).
    p-torsion : ∀ u → u * (1# - ⟦ p ⟧ ^ p₋₁) ≈ 1# → ∀ a → ⟦ p ⟧ *ₗ w a ≈ᴹ 0ᴹ
    p-torsion u unit a = begin
      x ≈⟨ ≈ᴹ-sym (*ₗ-identityˡ x) ⟩
      1# *ₗ x ≈⟨ *ₗ-congʳ (sym unit) ⟩
      (u * (1# - q)) *ₗ x ≈⟨ *ₗ-assoc u _ x ⟩
      u *ₗ ((1# - q) *ₗ x) ≈⟨ *ₗ-congˡ (*ₗ-distribʳ x 1# (- q)) ⟩
      u *ₗ (1# *ₗ x +ᴹ (- q) *ₗ x) ≈⟨ *ₗ-congˡ (+ᴹ-congˡ q-x) ⟩
      u *ₗ (1# *ₗ x +ᴹ -ᴹ x) ≈⟨ *ₗ-congˡ (≈ᴹ-trans (+ᴹ-congʳ (*ₗ-identityˡ x)) (-ᴹ‿inverseʳ x)) ⟩
      u *ₗ 0ᴹ ≈⟨ *ₗ-zeroʳ u ⟩
      0ᴹ ∎
      where
      q = ⟦ p ⟧ ^ p₋₁
      x = ⟦ p ⟧ *ₗ w a
      -- q·x = p^p·w(a) = p·w(a) = x, so (−q)·x = −x.
      qx : q *ₗ x ≈ᴹ x
      qx = begin
        q *ₗ x ≈⟨ ≈ᴹ-sym (*ₗ-assoc q ⟦ p ⟧ (w a)) ⟩
        (q * ⟦ p ⟧) *ₗ w a ≈⟨ *ₗ-congʳ (*-comm q ⟦ p ⟧) ⟩
        (⟦ p ⟧ ^ p) *ₗ w a ≈⟨ ≈ᴹ-sym (torsion p a) ⟩
        p × w a ≈⟨ ×-scale p (w a) ⟩
        x ∎
      q-x : (- q) *ₗ x ≈ᴹ -ᴹ x
      q-x = begin
        (- q) *ₗ x ≈⟨ ≈ᴹ-sym (+ᴹ-identityʳ _) ⟩
        (- q) *ₗ x +ᴹ 0ᴹ ≈⟨ +ᴹ-congˡ (≈ᴹ-sym (-ᴹ‿inverseʳ x)) ⟩
        (- q) *ₗ x +ᴹ (x +ᴹ -ᴹ x) ≈⟨ ≈ᴹ-sym (+ᴹ-assoc _ _ _) ⟩
        ((- q) *ₗ x +ᴹ x) +ᴹ -ᴹ x ≈⟨ +ᴹ-congʳ (≈ᴹ-trans (+ᴹ-congˡ (≈ᴹ-sym qx)) (≈ᴹ-trans (≈ᴹ-sym (*ₗ-distribʳ x (- q) q))
             (≈ᴹ-trans (*ₗ-congʳ (-‿inverseˡ q)) (*ₗ-zeroˡ x)))) ⟩
        0ᴹ +ᴹ -ᴹ x ≈⟨ +ᴹ-identityˡ _ ⟩
        -ᴹ x ∎
