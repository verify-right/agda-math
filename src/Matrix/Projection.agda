{-# OPTIONS --safe --without-K #-}
-- Orthogonal projections contract.
--
-- P is an n×n matrix over a commutative ring with P_ij = P_ji
-- (self-adjoint) and P² = P (idempotent). For the standard bilinear form
-- ⟨u, w⟩ = Σ uᵢwᵢ:
--   ⟨Pu, w⟩ = ⟨u, Pw⟩                                  (`adjoint`),
--   ⟨Pu, u − Pu⟩ = 0                                    (`orthogonal`),
--   ⟨u, u⟩ = ⟨Pu, Pu⟩ + ⟨u − Pu, u − Pu⟩                (`pythagoras`),
-- so over an ordered ring with nonnegative squares ⟨Pu, Pu⟩ ≤ ⟨u, u⟩
-- (`contraction`). Central self-adjoint idempotents of a group algebra
-- act this way on functions on the group (averages over subgroups,
-- isotypic projections), which is the finite form of the spectral
-- contraction used with them.
-- Reference: P. R. Halmos, Finite-Dimensional Vector Spaces, 2nd ed.,
--   Springer, 1958, §75 (perpendicular projections).
-- Related: grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Groups/CharacterTheory.lean (`IsCentralProj`).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Matrix.Projection {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ}
  (P : Fin n → Fin n → CommutativeRing.Carrier R)
  (symmetric : ∀ i j → CommutativeRing._≈_ R (P i j) (P j i))
  where

open CommutativeRing R
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+; *-distribˡ-sum; *-distribʳ-sum)
open import Matrix.Ring ring using (sum-neg)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; _:-_; con)
open import Data.Integer.Base using (+_)
import Probability.Order
import Data.Nat.Base
import Data.Fin.Base

Vector : Set c
Vector = Fin n → Carrier

⟨_,_⟩ : Vector → Vector → Carrier
⟨ u , w ⟩ = sum {n} (λ i → u i * w i)

apply : Vector → Vector
apply u i = sum {n} (λ j → P i j * u j)

_−_ : Vector → Vector → Vector
(u − w) i = u i + (- w i)

private
  ⟨⟩-cong : ∀ {u u′ w w′} → (∀ i → u i ≈ u′ i) → (∀ i → w i ≈ w′ i) → ⟨ u , w ⟩ ≈ ⟨ u′ , w′ ⟩
  ⟨⟩-cong e f = sum-cong-≋ {n} (λ i → *-cong (e i) (f i))

  ⟨⟩-sub : ∀ u w x → ⟨ u , w − x ⟩ ≈ ⟨ u , w ⟩ + (- ⟨ u , x ⟩)
  ⟨⟩-sub u w x = trans (sum-cong-≋ {n} (λ i → solve 3 (λ a b c → a :* (b :- c) := a :* b :- a :* c) refl (u i) (w i) (x i)))
    (trans (∑-distrib-+ {n} (λ i → u i * w i) (λ i → - (u i * x i))) (+-congˡ (sum-neg (λ i → u i * x i))))

  ⟨⟩-subˡ : ∀ u w x → ⟨ u − w , x ⟩ ≈ ⟨ u , x ⟩ + (- ⟨ w , x ⟩)
  ⟨⟩-subˡ u w x = trans (sum-cong-≋ {n} (λ i → solve 3 (λ a b c → (a :- b) :* c := a :* c :- b :* c) refl (u i) (w i) (x i)))
    (trans (∑-distrib-+ {n} (λ i → u i * x i) (λ i → - (w i * x i))) (+-congˡ (sum-neg (λ i → w i * x i))))

-- P is self-adjoint for ⟨_,_⟩.
adjoint : ∀ u w → ⟨ apply u , w ⟩ ≈ ⟨ u , apply w ⟩
adjoint u w = begin
  sum {n} (λ i → sum {n} (λ j → P i j * u j) * w i)
    ≈⟨ sum-cong-≋ {n} (λ i → *-distribʳ-sum {n} (w i) (λ j → P i j * u j)) ⟩
  sum {n} (λ i → sum {n} (λ j → P i j * u j * w i))
    ≈⟨ ∑-comm {n} {n} (λ i j → P i j * u j * w i) ⟩
  sum {n} (λ j → sum {n} (λ i → P i j * u j * w i))
    ≈⟨ sum-cong-≋ {n} (λ j → sum-cong-≋ {n} (λ i → trans (*-congʳ (*-congʳ (symmetric i j)))
         (solve 3 (λ p a b → p :* a :* b := a :* (p :* b)) refl (P j i) (u j) (w i)))) ⟩
  sum {n} (λ j → sum {n} (λ i → u j * (P j i * w i)))
    ≈⟨ sum-cong-≋ {n} (λ j → sym (*-distribˡ-sum {n} (u j) (λ i → P j i * w i))) ⟩
  sum {n} (λ j → u j * sum {n} (λ i → P j i * w i)) ∎

module Idempotent (idempotent : ∀ i k → sum {n} (λ j → P i j * P j k) ≈ P i k) where

  twice : ∀ u i → apply (apply u) i ≈ apply u i
  twice u i = begin
    sum {n} (λ j → P i j * sum {n} (λ k → P j k * u k))
      ≈⟨ sum-cong-≋ {n} (λ j → trans (*-distribˡ-sum {n} (P i j) (λ k → P j k * u k)) (sum-cong-≋ {n} (λ k → sym (*-assoc _ _ _)))) ⟩
    sum {n} (λ j → sum {n} (λ k → P i j * P j k * u k))
      ≈⟨ ∑-comm {n} {n} (λ j k → P i j * P j k * u k) ⟩
    sum {n} (λ k → sum {n} (λ j → P i j * P j k * u k))
      ≈⟨ sum-cong-≋ {n} (λ k → trans (sym (*-distribʳ-sum {n} (u k) (λ j → P i j * P j k))) (*-congʳ (idempotent i k))) ⟩
    sum {n} (λ k → P i k * u k) ∎

  orthogonal : ∀ u → ⟨ apply u , u − apply u ⟩ ≈ 0#
  orthogonal u = begin
    ⟨ apply u , u − apply u ⟩                         ≈⟨ ⟨⟩-sub (apply u) u (apply u) ⟩
    ⟨ apply u , u ⟩ + (- ⟨ apply u , apply u ⟩)       ≈⟨ +-congˡ (-‿cong (trans (adjoint u (apply u)) (⟨⟩-cong {u} {u} (λ _ → refl) (twice u)))) ⟩
    ⟨ apply u , u ⟩ + (- ⟨ u , apply u ⟩)             ≈⟨ +-congˡ (-‿cong (sym (adjoint u u))) ⟩
    ⟨ apply u , u ⟩ + (- ⟨ apply u , u ⟩)             ≈⟨ -‿inverseʳ _ ⟩
    0#                                                ∎

  pythagoras : ∀ u → ⟨ u , u ⟩ ≈ ⟨ apply u , apply u ⟩ + ⟨ u − apply u , u − apply u ⟩
  pythagoras u = sym (begin
    ⟨ p , p ⟩ + ⟨ u − p , u − p ⟩
      ≈⟨ +-congˡ (trans (⟨⟩-subˡ u p (u − p)) (+-congˡ (-‿cong (orthogonal u)))) ⟩
    ⟨ p , p ⟩ + (⟨ u , u − p ⟩ + (- 0#))
      ≈⟨ +-congˡ (+-cong (⟨⟩-sub u u p) (solve 0 (:- con (+ 0) := con (+ 0)) refl)) ⟩
    ⟨ p , p ⟩ + ((⟨ u , u ⟩ + (- ⟨ u , p ⟩)) + 0#)
      ≈⟨ final ⟩
    ⟨ u , u ⟩ ∎)
    where
    p = apply u
    -- ⟨u, Pu⟩ = ⟨Pu, Pu⟩ by adjointness and idempotence.
    up : ⟨ u , p ⟩ ≈ ⟨ p , p ⟩
    up = trans (⟨⟩-cong {u} {u} (λ _ → refl) (λ i → sym (twice u i))) (sym (adjoint u p))
    final : ⟨ p , p ⟩ + ((⟨ u , u ⟩ + (- ⟨ u , p ⟩)) + 0#) ≈ ⟨ u , u ⟩
    final = trans (+-congˡ (+-congʳ (+-congˡ (-‿cong up))))
      (solve 2 (λ a b → b :+ ((a :+ (:- b)) :+ con (+ 0)) := a) refl ⟨ u , u ⟩ ⟨ p , p ⟩)

  -- Over an ordered ring in which squares are nonnegative, P contracts.
  module Contraction {ℓ′} (O : Probability.Order.Ordered commutativeSemiring ℓ′)
    (square : ∀ x → Probability.Order.Ordered._≤_ O 0# (x * x)) where
    open Probability.Order.Ordered O

    private
      sum-nonneg : ∀ {k} (f : Fin k → Carrier) → (∀ i → 0# ≤ f i) → 0# ≤ sum {k} f
      sum-nonneg {Data.Nat.Base.zero} f h = ≤-reflexive refl
      sum-nonneg {Data.Nat.Base.suc k} f h = ≤-trans (≤-reflexive (sym (+-identityʳ 0#)))
        (+-mono (h Data.Fin.Base.zero) (sum-nonneg (λ i → f (Data.Fin.Base.suc i)) (λ i → h (Data.Fin.Base.suc i))))

    contraction : ∀ u → ⟨ apply u , apply u ⟩ ≤ ⟨ u , u ⟩
    contraction u = ≤-trans (≤-reflexive (sym (+-identityʳ _)))
      (≤-trans (+-mono (≤-reflexive refl) (sum-nonneg (λ i → (u − apply u) i * (u − apply u) i) (λ i → square _)))
        (≤-reflexive (sym (pythagoras u))))
