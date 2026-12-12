{-# OPTIONS --safe --without-K #-}
-- The spectrum of fixed-weight noise on 𝔽₂ⁿ.
--
-- Characters are multiplicative: χ_S(x ⊕ y) = χ_S(x)·χ_S(y), where
-- χ_S(x) = (−1)^{|S ∧ x|} (`multiplicative`). Adding a uniform word of
-- weight b therefore scales each character by a Krawtchouk value:
--   Σ_{|v| = b} χ_S(x ⊕ v) = χ_S(x) · K_b(|S|)                (`noise-eigen`),
-- with K_b(|S|) = K(|S|, n − |S|, b) (`Probability.Krawtchouk.K`). So the
-- fixed-weight noise operator T_b f(x) = Σ_{|v| = b} f(x ⊕ v) is diagonal in
-- the character basis, with eigenvalue K_b(|S|) on χ_S.
-- Reference: MacWilliams–Sloane, Ch. 5 §7 (Krawtchouk polynomials as
-- eigenvalues of the Hamming scheme); R. O'Donnell, Analysis of Boolean
-- Functions (2014), §2.4 (the noise operator T_ρ, product-noise analogue).
module Combinatorics.FixedWeightNoise where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_; if_then_else_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.List.Base using (List)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (Vector; tail; weight; zeros; common; vectors; odd)
open import Probability.Krawtchouk using (Σ; sgn; signed; K; character)
open import Combinatorics.KrawtchoukOrthogonality using (χ)

_⊕_ : ∀ {n} → Vector n → Vector n → Vector n
(x ⊕ y) i = x i xor y i

private
  sgn-suc : ∀ k → sgn (odd (suc k)) ≡ - sgn (odd k)
  sgn-suc k with odd k
  ... | true = refl
  ... | false = refl

  -- sgn (odd (ind b + k)) = sgn b · sgn (odd k).
  sgn-step : ∀ b k → sgn (odd ((if b then 1 else 0) ℕ.+ k)) ≡ sgn b * sgn (odd k)
  sgn-step true k = trans (sgn-suc k) (sym (ZP.-1*i≡-i _))
  sgn-step false k = sym (ZP.*-identityˡ _)

  bit : ∀ s a c → sgn (s ∧ (a xor c)) ≡ sgn (s ∧ a) * sgn (s ∧ c)
  bit false a c = refl
  bit true false false = refl
  bit true false true = refl
  bit true true false = refl
  bit true true true = refl

multiplicative : ∀ {n} (S x y : Vector n) → χ S (x ⊕ y) ≡ χ S x * χ S y
multiplicative {zero} S x y = refl
multiplicative {suc n} S x y = begin
  sgn (odd (b (S Fin.zero ∧ (x Fin.zero xor y Fin.zero)) ℕ.+ common (tail S) (tail (x ⊕ y))))
    ≡⟨ sgn-step (S Fin.zero ∧ (x Fin.zero xor y Fin.zero)) _ ⟩
  sgn (S Fin.zero ∧ (x Fin.zero xor y Fin.zero)) * χ (tail S) (tail x ⊕ tail y)
    ≡⟨ cong₂ _*_ (bit (S Fin.zero) (x Fin.zero) (y Fin.zero)) (multiplicative (tail S) (tail x) (tail y)) ⟩
  (sgn (S Fin.zero ∧ x Fin.zero) * sgn (S Fin.zero ∧ y Fin.zero)) * (χ (tail S) (tail x) * χ (tail S) (tail y))
    ≡⟨ swap4 (sgn (S Fin.zero ∧ x Fin.zero)) (sgn (S Fin.zero ∧ y Fin.zero)) (χ (tail S) (tail x)) (χ (tail S) (tail y)) ⟩
  (sgn (S Fin.zero ∧ x Fin.zero) * χ (tail S) (tail x)) * (sgn (S Fin.zero ∧ y Fin.zero) * χ (tail S) (tail y))
    ≡⟨ sym (cong₂ _*_ (sgn-step (S Fin.zero ∧ x Fin.zero) _) (sgn-step (S Fin.zero ∧ y Fin.zero) _)) ⟩
  χ S x * χ S y ∎
  where
  open ≡-Reasoning
  b : Bool → ℕ
  b c = if c then 1 else 0
  swap4 : ∀ a c d e → a * c * (d * e) ≡ a * d * (c * e)
  swap4 = Data.Integer.Tactic.RingSolver.solve-∀
    where import Data.Integer.Tactic.RingSolver

private
  Σ-mulˡ : ∀ {X : Set} c (f : X → ℤ) xs → Σ (λ x → c * f x) xs ≡ c * Σ f xs
  Σ-mulˡ c f List.[] = sym (ZP.*-zeroʳ c)
  Σ-mulˡ c f (x List.∷ xs) = trans (cong (λ t → c * f x ℤ.+ t) (Σ-mulˡ c f xs)) (sym (ZP.*-distribˡ-+ c (f x) _))

  Σ-cong : ∀ {X : Set} {f g : X → ℤ} → (∀ x → f x ≡ g x) → ∀ xs → Σ f xs ≡ Σ g xs
  Σ-cong e List.[] = refl
  Σ-cong e (x List.∷ xs) = cong₂ ℤ._+_ (e x) (Σ-cong e xs)

  if-mul : ∀ (c : Bool) a z → (if c then a * z else 0ℤ) ≡ a * (if c then z else 0ℤ)
  if-mul true a z = refl
  if-mul false a z = sym (ZP.*-zeroʳ a)

noise-eigen : ∀ {n} (S x : Vector n) b →
  Σ (λ v → if weight v ≡ᵇ b then χ S (x ⊕ v) else 0ℤ) (vectors n) ≡ χ S x * K (weight S) (zeros S) b
noise-eigen {n} S x b = begin
  Σ (λ v → if weight v ≡ᵇ b then χ S (x ⊕ v) else 0ℤ) (vectors n)
    ≡⟨ Σ-cong (λ v → trans (cong (λ t → if weight v ≡ᵇ b then t else 0ℤ) (multiplicative S x v)) (if-mul (weight v ≡ᵇ b) (χ S x) (χ S v))) (vectors n) ⟩
  Σ (λ v → χ S x * (if weight v ≡ᵇ b then χ S v else 0ℤ)) (vectors n)
    ≡⟨ Σ-mulˡ (χ S x) _ (vectors n) ⟩
  χ S x * signed S b
    ≡⟨ cong (χ S x *_) (character S b) ⟩
  χ S x * K (weight S) (zeros S) b ∎
  where open ≡-Reasoning
