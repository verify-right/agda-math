{-# OPTIONS --safe --without-K #-}
-- The multilinear extension as a sum over the Boolean cube, and the
-- multilinear equality kernel.
--
-- With χ_b from `Polynomial.Multilinear` and Σ over {0,1}ⁿ from
-- `Bits.Walsh`:
--   * MLE(w)(r) = Σ_b χ_b(r) · w(b) for every table w (`mle-sum`);
--   * eq̃(w, x) = Σ_b χ_b(w) · χ_b(x) equals
--     Πᵢ (wᵢxᵢ + (1 − wᵢ)(1 − xᵢ)) (`eq-product`);
--   * eq̃ factors over concatenated coordinates (`eq-append`).
-- Provenance:
--   CompPoly 5f57cef68c7b46332f66be491109c697ab51aa0d,
--   CompPoly/Multilinear/Basic.lean, namespace CompPoly.CMlPolynomialEval:
--   `eval_mle_eq_eval`, `eqTilde`, `eqTilde_eq_prod`, `eqTilde_append`
--   (tables on {0,1}ⁿ instead of coefficient vectors of length 2ⁿ).
-- Reference: J. Thaler, Proofs, Arguments, and Zero-Knowledge, §3.5,
-- Lemma 3.8 and equation (3.4),
-- https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf
open import Algebra.Bundles using (CommutativeRing)
module Multilinear.EqKernel {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _++_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Multilinear R using (Table; mle; χ)
open import Bits.Walsh R using (Σ; Σ-cong; Σ-+; Σ-*ˡ)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; con)
open import Data.Integer.Base using (+_)

mle-sum : ∀ {n} (w : Table n) rs → mle w rs ≈ Σ (λ b → χ b rs * w b)
mle-sum {zero} w [] = sym (*-identityˡ (w []))
mle-sum {suc n} w (r ∷ rs) = begin
  (1# - r) * mle (λ b → w (false ∷ b)) rs + r * mle (λ b → w (true ∷ b)) rs
    ≈⟨ +-cong (*-congˡ (mle-sum _ rs)) (*-congˡ (mle-sum _ rs)) ⟩
  (1# - r) * Σ (λ b → χ b rs * w (false ∷ b)) + r * Σ (λ b → χ b rs * w (true ∷ b))
    ≈⟨ +-cong (Σ-*ˡ {n} _ _) (Σ-*ˡ {n} _ _) ⟨
  Σ (λ b → (1# - r) * (χ b rs * w (false ∷ b))) + Σ (λ b → r * (χ b rs * w (true ∷ b)))
    ≈⟨ +-cong (Σ-cong {n} (λ b → sym (*-assoc _ _ _))) (Σ-cong {n} (λ b → sym (*-assoc _ _ _))) ⟩
  Σ (λ b → χ (false ∷ b) (r ∷ rs) * w (false ∷ b)) + Σ (λ b → χ (true ∷ b) (r ∷ rs) * w (true ∷ b))  ∎

eq : ∀ {n} → Vec Carrier n → Vec Carrier n → Carrier
eq ws xs = Σ (λ b → χ b ws * χ b xs)

-- Πᵢ (wᵢxᵢ + (1 − wᵢ)(1 − xᵢ)).
eq-factors : ∀ {n} → Vec Carrier n → Vec Carrier n → Carrier
eq-factors [] [] = 1#
eq-factors (w ∷ ws) (x ∷ xs) = (w * x + (1# - w) * (1# - x)) * eq-factors ws xs

eq-product : ∀ {n} (ws xs : Vec Carrier n) → eq ws xs ≈ eq-factors ws xs
eq-product [] [] = *-identityˡ 1#
eq-product {suc n} (w ∷ ws) (x ∷ xs) = begin
  Σ (λ b → ((1# - w) * χ b ws) * ((1# - x) * χ b xs)) + Σ (λ b → (w * χ b ws) * (x * χ b xs))
    ≈⟨ +-cong (Σ-cong {n} (λ b → regroup (1# - w) (1# - x) _ _)) (Σ-cong {n} (λ b → regroup w x _ _)) ⟩
  Σ (λ b → ((1# - w) * (1# - x)) * (χ b ws * χ b xs)) + Σ (λ b → (w * x) * (χ b ws * χ b xs))
    ≈⟨ +-cong (Σ-*ˡ {n} _ _) (Σ-*ˡ {n} _ _) ⟩
  ((1# - w) * (1# - x)) * eq ws xs + (w * x) * eq ws xs
    ≈⟨ +-comm _ _ ⟩
  (w * x) * eq ws xs + ((1# - w) * (1# - x)) * eq ws xs
    ≈⟨ distribʳ _ _ _ ⟨
  (w * x + (1# - w) * (1# - x)) * eq ws xs
    ≈⟨ *-congˡ (eq-product ws xs) ⟩
  (w * x + (1# - w) * (1# - x)) * eq-factors ws xs  ∎
  where
  regroup : ∀ a b p q → (a * p) * (b * q) ≈ (a * b) * (p * q)
  regroup = solve 4 (λ a b p q → (a :* p) :* (b :* q) := (a :* b) :* (p :* q)) refl

eq-factors-append : ∀ {m n} (w₁ x₁ : Vec Carrier m) (w₂ x₂ : Vec Carrier n) →
  eq-factors (w₁ ++ w₂) (x₁ ++ x₂) ≈ eq-factors w₁ x₁ * eq-factors w₂ x₂
eq-factors-append [] [] w₂ x₂ = sym (*-identityˡ _)
eq-factors-append (w ∷ w₁) (x ∷ x₁) w₂ x₂ =
  trans (*-congˡ (eq-factors-append w₁ x₁ w₂ x₂)) (sym (*-assoc _ _ _))

eq-append : ∀ {m n} (w₁ x₁ : Vec Carrier m) (w₂ x₂ : Vec Carrier n) →
  eq (w₁ ++ w₂) (x₁ ++ x₂) ≈ eq w₁ x₁ * eq w₂ x₂
eq-append w₁ x₁ w₂ x₂ = begin
  eq (w₁ ++ w₂) (x₁ ++ x₂)               ≈⟨ eq-product (w₁ ++ w₂) (x₁ ++ x₂) ⟩
  eq-factors (w₁ ++ w₂) (x₁ ++ x₂)       ≈⟨ eq-factors-append w₁ x₁ w₂ x₂ ⟩
  eq-factors w₁ x₁ * eq-factors w₂ x₂    ≈⟨ *-cong (eq-product w₁ x₁) (eq-product w₂ x₂) ⟨
  eq w₁ x₁ * eq w₂ x₂  ∎
