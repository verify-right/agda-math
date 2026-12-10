{-# OPTIONS --safe --without-K #-}
-- Uniform inputs conditioned on a deterministic history.
--
-- Let U be uniform on Fin N and H a deterministic history map. Given the
-- history h, U is uniform on the fibre S_h = {u : H u = h}, so an event G
-- has conditional mass |G ∩ S_h| / |S_h|. If at most b inputs are outside
-- S_h and |G ∩ S_h| ≤ a, then
--   |G ∩ S_h| · (N − b) ≤ a · |S_h|                    (`posterior-bound`),
-- i.e. the conditional mass is at most a/(N − b) when b < N. Randomized
-- histories need the likelihood-weighted posterior instead.
-- Source: ePrint 2026/2880, Theorem 1 (hiding) and Appendix D.1.
module Counting.ResidualUniform where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality
open import NumberTheory.KernelCount using (count)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

private
  -- #P + #¬P = N.
  split : ∀ N (P : ℕ → Bool) → count N P + count N (λ x → not (P x)) ≡ N
  split zero P = refl
  split (suc N) P with P N
  ... | true = trans (e₁ (count N P) (count N (λ x → not (P x)))) (cong suc (split N P))
    where e₁ : ∀ a b → a + 1 + (b + 0) ≡ suc (a + b)
          e₁ = solve-∀
  ... | false = trans (e₂ (count N P) (count N (λ x → not (P x)))) (cong suc (split N P))
    where e₂ : ∀ a b → a + 0 + (b + 1) ≡ suc (a + b)
          e₂ = solve-∀

posterior-bound : ∀ N (fibre G : ℕ → Bool) a b →
  count N (λ x → not (fibre x)) ≤ b → count N (λ x → G x ∧ fibre x) ≤ a →
  count N (λ x → G x ∧ fibre x) * (N ∸ b) ≤ a * count N fibre
posterior-bound N fibre G a b outside hits = *-mono-≤ hits (begin
  N ∸ b                                          ≤⟨ ∸-monoʳ-≤ N outside ⟩
  N ∸ count N (λ x → not (fibre x))              ≡⟨ cong (_∸ count N (λ x → not (fibre x))) (sym (split N fibre)) ⟩
  count N fibre + count N (λ x → not (fibre x)) ∸ count N (λ x → not (fibre x)) ≡⟨ m+n∸n≡m (count N fibre) (count N (λ x → not (fibre x))) ⟩
  count N fibre ∎)
  where open ≤-Reasoning
