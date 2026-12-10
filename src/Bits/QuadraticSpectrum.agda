{-# OPTIONS --safe --without-K #-}
-- The Walsh spectrum of a quadratic Boolean function.
--
-- Let q : 𝔽₂ⁿ → 𝔽₂ be quadratic: its polarization is linear in y,
-- q(h ⊕ y) = q(h) ⊕ q(y) ⊕ ⟨v_h, y⟩ for a vector v_h (`Quadratic`). The
-- radical is K = {h : v_h = 0}. For f = (−1)^q the autocorrelation is
--   (f ⋆ f)(h) = (−1)^q(h) · Σ_y (−1)^⟨v_h, y⟩ = (−1)^q(h) · δ(v_h, 0)
-- (`autocorrelation`), with δ(v, 0) = 2ⁿ if v = 0 and 0 otherwise.
-- Since W(f ⋆ f) = W(f)² (`Bits.Walsh.convolution`),
--   W_f(a)² = Σ_h χ_a(h)(−1)^q(h) δ(v_h, 0) = 2ⁿ Σ_{h∈K} (−1)^(q(h) + a·h)
-- (`spectrum-square`). For nondegenerate q (K = 0) this is W_f(a)² = 2ⁿ:
-- q is bent.
-- Provenance: the case of finite quadratic Fourier spectra in the
--   Cohen–Lenstra report (Proposition C.8(i)) cited by the quest file;
--   standard, e.g. C. Carlet, Boolean Functions for Cryptography and
--   Coding Theory, Cambridge University Press, 2021, Section 5.2
--   (quadratic functions). Derived from `Bits.Walsh.convolution`.
open import Algebra.Bundles using (CommutativeRing)
module Bits.QuadraticSpectrum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Bits.Walsh R
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

-- ⟨u, x⟩ over 𝔽₂.
dot : ∀ {n} → Bits n → Bits n → Bool
dot [] [] = false
dot (u ∷ us) (x ∷ xs) = (u ∧ x) xor dot us xs

zeros : ∀ {n} → Bits n
zeros = replicate _ false

private
  sign-xor′ : ∀ a b → sign (a xor b) ≈ sign a * sign b
  sign-xor′ false b = sym (*-identityˡ _)
  sign-xor′ true false = sym (*-identityʳ _)
  sign-xor′ true true = sym (sign-sq true)

  ⊕-comm : ∀ {n} (x y : Bits n) → x ⊕ y P.≡ y ⊕ x
  ⊕-comm [] [] = P.refl
  ⊕-comm (x ∷ xs) (y ∷ ys) = P.cong₂ _∷_ (xor-comm x y) (⊕-comm xs ys)
    where open import Data.Bool.Properties using (xor-comm)

  χ-zero : ∀ {n} (y : Bits n) → χ zeros y ≈ 1#
  χ-zero [] = refl
  χ-zero (y ∷ ys) = trans (*-identityˡ _) (χ-zero ys)

χ-dot : ∀ {n} (u x : Bits n) → χ u x ≈ sign (dot u x)
χ-dot [] [] = refl
χ-dot (u ∷ us) (x ∷ xs) = trans (*-congˡ (χ-dot us xs)) (sym (sign-xor′ (u ∧ x) (dot us xs)))

-- Σ_y (−1)^⟨v, y⟩ = δ(v, 0).
character-sum : ∀ {n} (v : Bits n) → Σ (λ y → χ v y) ≈ δ v zeros
character-sum {n} v = trans (Σ-cong {n} (λ y → sym (trans (*-congˡ (χ-zero y)) (*-identityʳ _)))) (orthogonality v zeros)

Quadratic : ∀ {n} → (Bits n → Bool) → (Bits n → Bits n) → Set
Quadratic q v = ∀ h y → q (h ⊕ y) P.≡ (q h xor q y) xor dot (v h) y

module _ {n} (q : Bits n → Bool) (v : Bits n → Bits n) (quadratic : Quadratic q v) where

  f : Bits n → Carrier
  f x = sign (q x)

  autocorrelation : ∀ h → (f ⋆ f) h ≈ sign (q h) * δ (v h) zeros
  autocorrelation h = begin
    Σ (λ y → sign (q y) * sign (q (h ⊕ y)))
      ≈⟨ Σ-cong {n} term ⟩
    Σ (λ y → sign (q h) * χ (v h) y)
      ≈⟨ Σ-*ˡ {n} (sign (q h)) (χ (v h)) ⟩
    sign (q h) * Σ (λ y → χ (v h) y)
      ≈⟨ *-congˡ (character-sum (v h)) ⟩
    sign (q h) * δ (v h) zeros ∎
    where
    term : ∀ y → sign (q y) * sign (q (h ⊕ y)) ≈ sign (q h) * χ (v h) y
    term y = begin
      sign (q y) * sign (q (h ⊕ y))
        ≈⟨ *-congˡ (reflexive (P.cong sign (quadratic h y))) ⟩
      sign (q y) * sign ((q h xor q y) xor dot (v h) y)
        ≈⟨ *-congˡ (trans (sign-xor′ (q h xor q y) (dot (v h) y)) (*-congʳ (sign-xor′ (q h) (q y)))) ⟩
      sign (q y) * (sign (q h) * sign (q y) * sign (dot (v h) y))
        ≈⟨ solve 3 (λ a b c → a :* (b :* a :* c) := b :* (a :* a) :* c) refl (sign (q y)) (sign (q h)) _ ⟩
      sign (q h) * (sign (q y) * sign (q y)) * sign (dot (v h) y)
        ≈⟨ *-cong (trans (*-congˡ (sign-sq (q y))) (*-identityʳ _)) (sym (χ-dot (v h) y)) ⟩
      sign (q h) * χ (v h) y ∎

  -- W_f(a)² = Σ_h χ_a(h)(−1)^q(h) δ(v_h, 0).
  spectrum-square : ∀ a → W f a * W f a ≈ Σ (λ h → χ a h * (sign (q h) * δ (v h) zeros))
  spectrum-square a = trans (sym (convolution f f a)) (Σ-cong {n} (λ h → *-congˡ (autocorrelation h)))
