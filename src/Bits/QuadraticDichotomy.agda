{-# OPTIONS --safe --without-K #-}
-- The Walsh spectrum of a quadratic Boolean function takes two values.
--
-- Let q : 𝔽₂ⁿ → 𝔽₂ be quadratic with polarization v (`Quadratic`) and
-- radical K = {h : v_h = 0}, and let f = (−1)^q. By
-- `Bits.QuadraticSpectrum.spectrum-square`,
--   W_f(a)² = Σ_h T(h),   T(h) = χ_a(h)·(−1)^q(h)·δ(v_h, 0).
-- On K, φ(h) = q(h) + ⟨a, h⟩ is additive (`additive`), so (`dichotomy`):
--   * if φ vanishes on K, then T(h) = δ(v_h, 0) and
--     W_f(a)² = Σ_h δ(v_h, 0) = 2ⁿ·|K|;
--   * if φ(k) = 1 for some k ∈ K, then T(h ⊕ k) = −T(h) for every h, so
--     translating by k gives W_f(a)² = −W_f(a)², i.e. 2·W_f(a)² = 0.
-- In a ring without 2-torsion (ℤ, ℚ, ℝ) the second case is W_f(a) = 0.
-- The facts used about v are its symmetry ⟨v_h, y⟩ = ⟨v_y, h⟩ (`symmetric`)
-- and v_{h⊕k} = v_h for k ∈ K, tested against every y (`v-shift`); both
-- follow from the polarization identity.
-- Reference: C. Carlet, Boolean Functions for Cryptography and Coding
--   Theory, Cambridge University Press, 2021, Section 5.2 (the Walsh
--   spectrum of a quadratic function is {0, ±2^((n+k)/2)}, k = dim K).
open import Algebra.Bundles using (CommutativeRing)
module Bits.QuadraticDichotomy {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; not)
import Data.Bool.Properties as B
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Properties as V
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Bits.Walsh R
open import Bits.QuadraticSpectrum R using (dot; zeros; χ-dot; character-sum; Quadratic; spectrum-square)
open import Bits.Xor using (⊕-comm; ⊕-assoc)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
import Ring.IntegerSolver
private module 𝔹 = Ring.IntegerSolver B.xor-∧-commutativeRing

------------------------------------------------------------------------
-- Boolean facts

private
  cancel : ∀ s {x y} → s xor x P.≡ s xor y → x P.≡ y
  cancel false e = e
  cancel true e = B.not-injective e

  sign-xor : ∀ a b → sign (a xor b) ≈ sign a * sign b
  sign-xor false b = sym (*-identityˡ _)
  sign-xor true false = sym (*-identityʳ _)
  sign-xor true true = sym (sign-sq true)

dot-zeros : ∀ {n} (y : Bits n) → dot zeros y P.≡ false
dot-zeros [] = P.refl
dot-zeros (y ∷ ys) = dot-zeros ys

dot-⊕ : ∀ {n} (w x y : Bits n) → dot w (x ⊕ y) P.≡ dot w x xor dot w y
dot-⊕ [] [] [] = P.refl
dot-⊕ (w ∷ ws) (x ∷ xs) (y ∷ ys) = P.trans (P.cong ((w ∧ (x xor y)) xor_) (dot-⊕ ws xs ys))
  (𝔹.solve 5 (λ w x y a b → w 𝔹.:* (x 𝔹.:+ y) 𝔹.:+ (a 𝔹.:+ b) 𝔹.:= (w 𝔹.:* x 𝔹.:+ a) 𝔹.:+ (w 𝔹.:* y 𝔹.:+ b)) P.refl w x y (dot ws xs) (dot ws ys))

-- A decision procedure for ∃ over 𝔽₂ⁿ.
search : ∀ {n} (Q : Bits n → Set) → (∀ x → Dec (Q x)) → Dec (∃ Q)
search {zero} Q d with d []
... | yes q = yes ([] , q)
... | no ¬q = no λ { ([] , q) → ¬q q }
search {suc n} Q d with search (λ x → Q (false ∷ x)) (λ x → d (false ∷ x)) | search (λ x → Q (true ∷ x)) (λ x → d (true ∷ x))
... | yes (x , q) | _ = yes (false ∷ x , q)
... | no _ | yes (x , q) = yes (true ∷ x , q)
... | no ¬f | no ¬t = no λ { (false ∷ x , q) → ¬f (x , q) ; (true ∷ x , q) → ¬t (x , q) }

------------------------------------------------------------------------
-- The radical

module _ {n} (q : Bits n → Bool) (v : Bits n → Bits n) (quadratic : Quadratic q v) where

  symmetric : ∀ h y → dot (v h) y P.≡ dot (v y) h
  symmetric h y = cancel (q h xor q y) (P.trans (P.sym (quadratic h y))
    (P.trans (P.cong q (⊕-comm h y)) (P.trans (quadratic y h) (P.cong (_xor dot (v y) h) (B.xor-comm (q y) (q h))))))

  module Radical (k : Bits n) (vk : v k P.≡ zeros) where

    cross : ∀ h → dot (v h) k P.≡ false
    cross h = P.trans (symmetric h k) (P.trans (P.cong (λ w → dot w h) vk) (dot-zeros h))

    -- q is additive along K.
    additive : ∀ h → q (h ⊕ k) P.≡ q h xor q k
    additive h = P.trans (quadratic h k) (P.trans (P.cong ((q h xor q k) xor_) (cross h)) (B.xor-identityʳ _))

    v-shift : ∀ h y → dot (v (h ⊕ k)) y P.≡ dot (v h) y
    v-shift h y = cancel ((q h xor q k) xor q y) (P.trans
      (P.cong (λ z → (z xor q y) xor dot (v (h ⊕ k)) y) (P.sym (additive h))) (P.trans
      (P.sym (quadratic (h ⊕ k) y)) (P.trans
      (P.cong q (⊕-assoc h k y)) (P.trans
      (quadratic h (k ⊕ y)) (P.trans
      (P.cong₂ (λ a b → (q h xor a) xor b)
        (P.trans (quadratic k y) (P.cong ((q k xor q y) xor_) (P.trans (P.cong (λ w → dot w y) vk) (dot-zeros y))))
        (P.trans (dot-⊕ (v h) k y) (P.cong (_xor dot (v h) y) (cross h))))
      (𝔹.solve 4 (λ a b c d → (a 𝔹.:+ ((b 𝔹.:+ c) 𝔹.:+ 𝔹.con (+ 0))) 𝔹.:+ (𝔹.con (+ 0) 𝔹.:+ d) 𝔹.:= ((a 𝔹.:+ b) 𝔹.:+ c) 𝔹.:+ d)
        P.refl (q h) (q k) (q y) (dot (v h) y)))))))

    δ-shift : ∀ h → δ (v (h ⊕ k)) zeros ≈ δ (v h) zeros
    δ-shift h = begin
      δ (v (h ⊕ k)) zeros                 ≈⟨ character-sum (v (h ⊕ k)) ⟨
      Σ (λ y → χ (v (h ⊕ k)) y)           ≈⟨ Σ-cong {n} (λ y → trans (χ-dot (v (h ⊕ k)) y) (trans (reflexive (P.cong sign (v-shift h y))) (sym (χ-dot (v h) y)))) ⟩
      Σ (λ y → χ (v h) y)                 ≈⟨ character-sum (v h) ⟩
      δ (v h) zeros ∎

------------------------------------------------------------------------
-- The dichotomy

  private
    f : Bits n → Carrier
    f x = sign (q x)

    T : Bits n → Bits n → Carrier
    T a h = χ a h * (sign (q h) * δ (v h) zeros)

  -- φ_a(h) = ⟨a, h⟩ + q(h).
  φ : Bits n → Bits n → Bool
  φ a h = dot a h xor q h

  private
    sign-φ : ∀ a h → χ a h * sign (q h) ≈ sign (φ a h)
    sign-φ a h = trans (*-congʳ (χ-dot a h)) (sym (sign-xor (dot a h) (q h)))

  -- If φ_a(k) = 1 for some k in the radical, W_f(a)² + W_f(a)² = 0.
  cancelling : ∀ a k → v k P.≡ zeros → φ a k P.≡ true → W f a * W f a + W f a * W f a ≈ 0#
  cancelling a k vk φk = trans (+-cong (spectrum-square q v quadratic a) (spectrum-square q v quadratic a))
    (trans (+-congʳ antisymmetric) (solve 1 (λ s → (:- con (+ 1)) :* s :+ s := con (+ 0)) refl _))
    where
    open Radical k vk
    flip : ∀ h → T a (h ⊕ k) ≈ - 1# * T a h
    flip h = begin
      χ a (h ⊕ k) * (sign (q (h ⊕ k)) * δ (v (h ⊕ k)) zeros)
        ≈⟨ *-cong (χ-⊕ a h k) (*-cong (trans (reflexive (P.cong sign (additive h))) (sign-xor (q h) (q k))) (δ-shift h)) ⟩
      (χ a h * χ a k) * ((sign (q h) * sign (q k)) * δ (v h) zeros)
        ≈⟨ solve 5 (λ x y s t d → (x :* y) :* ((s :* t) :* d) := (y :* t) :* (x :* (s :* d))) refl (χ a h) (χ a k) (sign (q h)) (sign (q k)) (δ (v h) zeros) ⟩
      (χ a k * sign (q k)) * T a h
        ≈⟨ *-congʳ (trans (sign-φ a k) (reflexive (P.cong sign φk))) ⟩
      - 1# * T a h ∎
    antisymmetric : Σ (T a) ≈ - 1# * Σ (T a)
    antisymmetric = begin
      Σ (T a)                       ≈⟨ Σ-translate (T a) k ⟨
      Σ (λ h → T a (h ⊕ k))         ≈⟨ Σ-cong {n} flip ⟩
      Σ (λ h → - 1# * T a h)        ≈⟨ Σ-*ˡ {n} (- 1#) (T a) ⟩
      - 1# * Σ (T a) ∎

  -- If φ_a vanishes on the radical, W_f(a)² = Σ_h δ(v_h, 0) = 2ⁿ·|K|.
  constant : ∀ a → (∀ h → v h P.≡ zeros → φ a h P.≡ false) → W f a * W f a ≈ Σ (λ h → δ (v h) zeros)
  constant a vanish = trans (spectrum-square q v quadratic a) (Σ-cong {n} term)
    where
    term : ∀ h → T a h ≈ δ (v h) zeros
    term h with V.≡-dec B._≟_ (v h) zeros
    ... | yes e = trans (sym (*-assoc _ _ _)) (trans (*-congʳ (trans (sign-φ a h) (reflexive (P.cong sign (vanish h e))))) (*-identityˡ _))
    ... | no ne = trans (*-congˡ (trans (*-congˡ (δ-off ne)) (zeroʳ _))) (trans (zeroʳ _) (sym (δ-off ne)))

  dichotomy : ∀ a → (W f a * W f a ≈ Σ (λ h → δ (v h) zeros)) ⊎ (W f a * W f a + W f a * W f a ≈ 0#)
  dichotomy a with search (λ k → v k P.≡ zeros × φ a k P.≡ true) (λ k → V.≡-dec B._≟_ (v k) zeros ×? (φ a k B.≟ true))
    where open import Relation.Nullary.Decidable.Core using (_×?_)
  ... | yes (k , vk , φk) = inj₂ (cancelling a k vk φk)
  ... | no none = inj₁ (constant a vanish)
    where
    vanish : ∀ h → v h P.≡ zeros → φ a h P.≡ false
    vanish h vh with φ a h in eq
    ... | false = P.refl
    ... | true = ⊥-elim (none (h , vh , eq))
