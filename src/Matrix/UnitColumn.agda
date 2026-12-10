{-# OPTIONS --safe --without-K #-}
-- A vector with a unit entry is a column of an invertible matrix.
--
-- Let v ∈ Rⁿ with u·v_j = 1. Replace column j of the identity by v:
--   C = I + (v − e_j)e_jᵀ,   C_{aj} = v_a                  (`column`),
-- and D = I + (w − e_j)e_jᵀ with w = e_j + u(e_j − v). Then D·C = C·D = I
-- (`invertible`): both products are I + (·)e_jᵀ with a correction that
-- vanishes because u·v_j = 1. Columns can be permuted afterwards to place
-- v at any position.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/LinearAlgebra/TensorChains.lean,
--   `New.exists_GL_smul_single` (constructive port with the inverse given;
--   the column position is the unit's position).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.UnitColumn {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring
open import Matrix.Equivalence R using (Invertible)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
open import Data.Integer.Base using (+_)

private
  I-sym : ∀ {n} (a b : Fin n) → I a b ≈ I b a
  I-sym zero zero = refl
  I-sym zero (suc b) = refl
  I-sym (suc a) zero = refl
  I-sym (suc a) (suc b) = I-sym a b

  I-diag : ∀ {n} (a : Fin n) → I a a ≈ 1#
  I-diag zero = refl
  I-diag (suc a) = I-diag a

  -- Σ_k (I_{ak} + I_{kj}·x)·f_k = f_a + x·f_j.
  rank-one : ∀ {n} (a j : Fin n) x (f : Fin n → Carrier) → sum (λ k → (I a k + I k j * x) * f k) ≈ f a + x * f j
  rank-one {n} a j x f = begin
    sum (λ k → (I a k + I k j * x) * f k)
      ≈⟨ sum-cong-≋ {n} (λ k → solve 4 (λ i i′ x y → (i :+ i′ :* x) :* y := i :* y :+ x :* (i′ :* y)) refl (I a k) (I k j) x (f k)) ⟩
    sum (λ k → I a k * f k + x * (I k j * f k))
      ≈⟨ ∑-distrib-+ (λ k → I a k * f k) (λ k → x * (I k j * f k)) ⟩
    sum (λ k → I a k * f k) + sum (λ k → x * (I k j * f k))
      ≈⟨ +-cong (delta-left a f) (trans (sym (*-distribˡ-sum x (λ k → I k j * f k))) (*-congˡ (trans (sum-cong-≋ {n} (λ k → *-congʳ (I-sym k j))) (delta-left j f)))) ⟩
    f a + x * f j ∎
    where open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)

module _ {n} (v : Fin n → Carrier) (j : Fin n) (u : Carrier) (unit : u * v j ≈ 1#) where

  C D : Matrix n n
  C a b = I a b + I b j * (v a - I a j)
  D a b = I a b + I b j * (w a - I a j)
    where w = λ a → I a j + u * (I a j - v a)

  column : ∀ a → C a j ≈ v a
  column a = trans (+-congˡ (*-congʳ (I-diag j))) (solve 2 (λ i x → i :+ con (+ 1) :* (x :- i) := x) refl (I a j) (v a))

  private
    w : Fin n → Carrier
    w a = I a j + u * (I a j - v a)

    w-j : w j ≈ u
    w-j = trans (+-cong (I-diag j) (*-congˡ (+-congʳ (I-diag j))))
      (trans (solve 2 (λ u x → con (+ 1) :+ u :* (con (+ 1) :- x) := con (+ 1) :+ u :- u :* x) refl u (v j)) (trans (+-congˡ (-‿cong unit)) (solve 1 (λ u → con (+ 1) :+ u :- con (+ 1) := u) refl u)))

  invertible : Invertible C
  invertible = record { inverse = D ; left = left ; right = right }
    where
    -- (D·C)_{ab} = C_{ab} + (w_a − I_{aj})·C_{jb} = I_{ab}.
    left : D · C ≋ I
    left a b = begin
      sum (λ k → (I a k + I k j * (w a - I a j)) * C k b)
        ≈⟨ rank-one a j (w a - I a j) (λ k → C k b) ⟩
      C a b + (w a - I a j) * C j b
        ≈⟨ +-congˡ (*-congˡ (+-cong (I-sym j b) (*-congˡ (+-congˡ (-‿cong (I-diag j)))))) ⟩
      C a b + (w a - I a j) * (I b j + I b j * (v j - 1#))
        ≈⟨ solve 6 (λ i δ x y u vj → i :+ δ :* (x :- y) :+ (y :+ u :* (y :- x) :- y) :* (δ :+ δ :* (vj :- con (+ 1))) := i :+ δ :* (x :- y) :* (con (+ 1) :- u :* vj)) refl (I a b) (I b j) (v a) (I a j) u (v j) ⟩
      I a b + I b j * (v a - I a j) * (1# - u * v j)
        ≈⟨ +-congˡ (*-congˡ (trans (+-congˡ (-‿cong unit)) (-‿inverseʳ 1#))) ⟩
      I a b + I b j * (v a - I a j) * 0#
        ≈⟨ trans (+-congˡ (zeroʳ _)) (+-identityʳ (I a b)) ⟩
      I a b ∎

    -- (C·D)_{ab} = D_{ab} + (v_a − I_{aj})·D_{jb} = I_{ab}.
    right : C · D ≋ I
    right a b = begin
      sum (λ k → (I a k + I k j * (v a - I a j)) * D k b)
        ≈⟨ rank-one a j (v a - I a j) (λ k → D k b) ⟩
      D a b + (v a - I a j) * D j b
        ≈⟨ +-congˡ (*-congˡ (+-cong (I-sym j b) (*-congˡ (+-cong w-j (-‿cong (I-diag j)))))) ⟩
      D a b + (v a - I a j) * (I b j + I b j * (u - 1#))
        ≈⟨ solve 5 (λ i δ x y u → i :+ δ :* (y :+ u :* (y :- x) :- y) :+ (x :- y) :* (δ :+ δ :* (u :- con (+ 1))) := i) refl (I a b) (I b j) (v a) (I a j) u ⟩
      I a b ∎
