{-# OPTIONS --safe --without-K #-}
-- Error-locator polynomials and the key equation.
--
-- For roots a₀, …, a_{t−1} in a commutative ring, the coefficients
--   λ(0, 0) = 1,  λ(t+1, k) = λ(t, k−1) − a_t·λ(t, k)              (`λc`)
-- expand Λ_t(y) = ∏_{l<t} (y − a_l) = Σ_{k ≤ t} λ(t, k)·yᵏ        (`locator-eval`),
-- and Λ_t(a_l) = 0 for l < t (`locator-root`).
-- If every position i with eᵢ ≠ 0 has xᵢ among the roots, then
-- eᵢ·Λ_t(xᵢ) = 0, so by `Codes.ReedSolomonDual.key-equation` the syndromes
-- of e satisfy Σ_k λ(t, k)·S_{j+k} = 0 for all j            (`locator-key`).
-- With a_l = q^l this is `Combinatorics.QNewtonInversion.newton-power`.
-- Reference: Roth, Introduction to Coding Theory (2006), §6.3;
-- W. W. Peterson, IRE Trans. Inform. Theory 6 (1960), 459–470.
open import Algebra.Bundles using (CommutativeRing)
module Codes.ErrorLocator {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_)
open import Algebra.ResidueSum R using (eval)
open import Codes.ReedSolomonDual R using (syndrome; key-equation)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Data.Fin.Base using (toℕ)

module _ (a : ℕ → Carrier) where

  λc : ℕ → ℕ → Carrier
  λc zero zero = 1#
  λc zero (suc k) = 0#
  λc (suc t) zero = - (a t * λc t 0)
  λc (suc t) (suc k) = λc t k - a t * λc t (suc k)

  -- ∏_{l<t} (y − a_l).
  Λ : ℕ → Carrier → Carrier
  Λ zero y = 1#
  Λ (suc t) y = Λ t y * (y - a t)

  -- Σ_{k ≤ m} f k.
  up : ℕ → (ℕ → Carrier) → Carrier
  up zero f = f 0
  up (suc m) f = up m f + f (suc m)

  private
    up-cong : ∀ m {f g : ℕ → Carrier} → (∀ k → f k ≈ g k) → up m f ≈ up m g
    up-cong zero h = h 0
    up-cong (suc m) h = +-cong (up-cong m h) (h (suc m))

    up-- : ∀ m (f g : ℕ → Carrier) → up m (λ k → f k - g k) ≈ up m f - up m g
    up-- zero f g = refl
    up-- (suc m) f g = trans (+-congʳ (up-- m f g)) (solve 4 (λ p q r s → (p :- q) :+ (r :- s) := (p :+ r) :- (q :+ s)) refl (up m f) (up m g) _ _)

    up-*ˡ : ∀ m b (f : ℕ → Carrier) → up m (λ k → b * f k) ≈ b * up m f
    up-*ˡ zero b f = refl
    up-*ˡ (suc m) b f = trans (+-congʳ (up-*ˡ m b f)) (sym (distribˡ b (up m f) _))

    up-shift : ∀ m (f : ℕ → Carrier) → up (suc m) f ≈ f 0 + up m (λ k → f (suc k))
    up-shift zero f = refl
    up-shift (suc m) f = trans (+-congʳ (up-shift m f)) (+-assoc (f 0) _ _)

    λ-vanish : ∀ t k → t < k → λc t k ≈ 0#
    λ-vanish zero (suc k) _ = refl
    λ-vanish (suc t) (suc k) (ℕ.s≤s t<k) = trans (+-cong (λ-vanish t k t<k) (-‿cong (trans (*-congˡ (λ-vanish t (suc k) (ℕP.m<n⇒m<1+n t<k))) (zeroʳ _))))
      (trans (+-identityˡ _) (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)))

  locator-eval : ∀ t y → Λ t y ≈ up t (λ k → λc t k * y ^ k)
  locator-eval zero y = sym (*-identityʳ 1#)
  locator-eval (suc t) y = begin
    Λ t y * (y - A)
      ≈⟨ *-congʳ (locator-eval t y) ⟩
    up t (λ k → λc t k * y ^ k) * (y - A)
      ≈⟨ trans (*-comm _ _) (trans (sym (up-*ˡ t (y - A) _)) (up-cong t split)) ⟩
    up t (λ k → λc t k * y ^ suc k - A * (λc t k * y ^ k))
      ≈⟨ up-- t _ _ ⟩
    P - B
      ≈⟨ +-congˡ (-‿cong B-shift) ⟩
    P - (A * (λc t 0 * y ^ 0) + up t (λ k → A * (λc t (suc k) * y ^ suc k)))
      ≈⟨ solve 3 (λ p h r → p :- (h :+ r) := (:- h) :+ (p :- r)) refl P _ _ ⟩
    - (A * (λc t 0 * y ^ 0)) + (P - up t (λ k → A * (λc t (suc k) * y ^ suc k)))
      ≈⟨ +-cong head (trans (sym (up-- t _ _)) (up-cong t coeff)) ⟩
    λc (suc t) 0 * y ^ 0 + up t (λ k → λc (suc t) (suc k) * y ^ suc k)
      ≈⟨ sym (up-shift t (λ k → λc (suc t) k * y ^ k)) ⟩
    up (suc t) (λ k → λc (suc t) k * y ^ k) ∎
    where
    A = a t
    P = up t (λ k → λc t k * y ^ suc k)
    B = up t (λ k → A * (λc t k * y ^ k))
    split : ∀ k → (y - A) * (λc t k * y ^ k) ≈ λc t k * y ^ suc k - A * (λc t k * y ^ k)
    split k = solve 4 (λ y p c u → (y :- p) :* (c :* u) := c :* (y :* u) :- p :* (c :* u)) refl y A (λc t k) (y ^ k)
    B-shift : B ≈ A * (λc t 0 * y ^ 0) + up t (λ k → A * (λc t (suc k) * y ^ suc k))
    B-shift = trans (sym (+-identityʳ B)) (trans (+-congˡ (sym top)) (up-shift t (λ k → A * (λc t k * y ^ k))))
      where
      top : A * (λc t (suc t) * y ^ suc t) ≈ 0#
      top = trans (*-congˡ (trans (*-congʳ (λ-vanish t (suc t) (ℕP.n<1+n t))) (zeroˡ _))) (zeroʳ _)
    head : - (A * (λc t 0 * y ^ 0)) ≈ λc (suc t) 0 * y ^ 0
    head = solve 3 (λ p c u → :- (p :* (c :* u)) := (:- (p :* c)) :* u) refl A (λc t 0) (y ^ 0)
    coeff : ∀ k → λc t k * y ^ suc k - A * (λc t (suc k) * y ^ suc k) ≈ λc (suc t) (suc k) * y ^ suc k
    coeff k = solve 4 (λ p r b u → p :* u :- r :* (b :* u) := (p :- r :* b) :* u) refl (λc t k) A (λc t (suc k)) (y ^ suc k)

  -- Λ_t vanishes at every root.
  locator-root : ∀ t l → l < t → Λ t (a l) ≈ 0#
  locator-root (suc t) l l<t with ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred l<t)
  ... | inj₁ l<t′ = trans (*-congʳ (locator-root t l l<t′)) (zeroˡ _)
  ... | inj₂ e = trans (*-congˡ (trans (+-congˡ (-‿cong (reflexive (P.cong a (P.sym e))))) (-‿inverseʳ (a l)))) (zeroʳ _)
    where import Relation.Binary.PropositionalEquality as P

  private
    Λ-cong : ∀ t {y z} → y ≈ z → Λ t y ≈ Λ t z
    Λ-cong zero e = refl
    Λ-cong (suc t) e = *-cong (Λ-cong t e) (+-congʳ e)

    sum-up : ∀ m (f : ℕ → Carrier) → sum {suc m} (λ k → f (toℕ k)) ≈ up m f
    sum-up zero f = +-identityʳ (f 0)
    sum-up (suc m) f = trans (+-congˡ (sum-up m (λ k → f (suc k)))) (sym (up-shift m f))

  -- Errors supported on the roots satisfy the key equation with Λ_t.
  locator-key : ∀ {n} (x : Fin n → Carrier) ι (e : Fin n → Carrier) t →
    (∀ i → e i ≈ 0# ⊎ ∃ λ l → l < t × x i ≈ a l) →
    ∀ j → sum {suc t} (λ k → λc t (toℕ k) * syndrome x ι (j ℕ.+ toℕ k) e) ≈ 0#
  locator-key x ι e t supported = key-equation x ι e (λc t) t locates
    where
    locates : ∀ i → e i * eval (λc t) t (x i) ≈ 0#
    locates i with supported i
    ... | inj₁ z = trans (*-congʳ z) (zeroˡ _)
    ... | inj₂ (l , l<t , xi≈al) = trans (*-congˡ (trans (sum-up t (λ k → λc t k * x i ^ k)) (sym (locator-eval t (x i)))))
        (trans (*-congˡ (trans (Λ-cong t xi≈al) (locator-root t l l<t))) (zeroʳ _))
