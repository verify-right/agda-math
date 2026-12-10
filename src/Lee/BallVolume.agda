{-# OPTIONS --safe --without-K #-}
-- Volumes of integer Lee balls (Delannoy numbers).
--
-- The number of points x ∈ ℤⁿ with |x₁| + ⋯ + |xₙ| ≤ r satisfies, by
-- slicing on the first coordinate a (two signs when a ≠ 0, remaining
-- radius r − |a|),
--   V 0 r = 1,   V (n + 1) r = V n r + 2 · Σ_{k < r} V n k,
-- which is taken as the definition of V here (`V`); the bijection with
-- lattice points is not formalized. Results:
--   * the Delannoy recurrence
--     V (n+1) (r+1) = V (n+1) r + V n (r+1) + V n r          (`delannoy`);
--   * symmetry between dimension and radius, V n r = V r n    (`symmetric`);
--   * V 1 r = 2r + 1 and V n 1 = 2n + 1                       (`line`, `unit`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/LeeCode/Defs.lean,
--   `PaperLib.InformationTheory.leeSphereVolume_succ_succ`,
--   `leeSphereVolume_symm`, `leeSphereVolume_one_left`,
--   `leeSphereVolume_one_right` (the source defines the volume by the
--   closed form Σⱼ 2ʲ C(n, j) C(r, j); here it is defined by slicing).
-- Reference: S. W. Golomb, L. R. Welch, "Perfect codes in the Lee metric
-- and the packing of polyominoes", SIAM J. Appl. Math. 18 (1970), 302–317;
-- OEIS A008288 (Delannoy numbers).
module Lee.BallVolume where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality

mutual
  V : ℕ → ℕ → ℕ
  V zero r = 1
  V (suc n) r = V n r + 2 * below n r

  -- Σ_{k < r} V n k.
  below : ℕ → ℕ → ℕ
  below n zero = 0
  below n (suc r) = below n r + V n r

delannoy : ∀ n r → V (suc n) (suc r) ≡ V (suc n) r + V n (suc r) + V n r
delannoy n r = arith (V n (suc r)) (V n r) (below n r)
  where
  arith : ∀ a b s → a + 2 * (s + b) ≡ (b + 2 * s) + a + b
  arith = solve-∀

V-zero : ∀ n → V n zero ≡ 1
V-zero zero = refl
V-zero (suc n) = trans (+-identityʳ (V n zero)) (V-zero n)

symmetric : ∀ n r → V n r ≡ V r n
symmetric zero zero = refl
symmetric zero (suc r) = sym (V-zero (suc r))
symmetric (suc n) zero = V-zero (suc n)
symmetric (suc n) (suc r) = begin
  V (suc n) (suc r)                          ≡⟨ delannoy n r ⟩
  V (suc n) r + V n (suc r) + V n r          ≡⟨ cong₂ (λ a b → a + b + V n r) (symmetric (suc n) r) (symmetric n (suc r)) ⟩
  V r (suc n) + V (suc r) n + V n r          ≡⟨ cong (V r (suc n) + V (suc r) n +_) (symmetric n r) ⟩
  V r (suc n) + V (suc r) n + V r n          ≡⟨ cong (_+ V r n) (+-comm (V r (suc n)) _) ⟩
  V (suc r) n + V r (suc n) + V r n          ≡⟨ sym (delannoy r n) ⟩
  V (suc r) (suc n)  ∎
  where open ≡-Reasoning

line : ∀ r → V 1 r ≡ 2 * r + 1
line zero = refl
line (suc r) = trans (delannoy 0 r) (trans (cong (λ t → t + 1 + 1) (line r)) (arith r))
  where
  arith : ∀ r → 2 * r + 1 + 1 + 1 ≡ 2 * suc r + 1
  arith = solve-∀

unit : ∀ n → V n 1 ≡ 2 * n + 1
unit n = trans (symmetric n 1) (line n)
