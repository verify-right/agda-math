{-# OPTIONS --safe --without-K #-}
-- Replacing values by orbit means changes square sums by orbit variances.
--
-- For x₀, …, x_{k−1} and m with k·m = Σᵢ xᵢ (m is the mean; no division),
--   Σᵢ xᵢ² − k·m² = Σᵢ (xᵢ − m)²                         (`variance`).
-- For values p on a set partitioned into orbits O (blocks of
-- `Counting.Blocks`) with orbit means m_O and weights w_O constant on
-- each orbit,
--   Σ_M w_{O(M)}·(p(M)² − m_{O(M)}²) = Σ_O w_O·D_O,   D_O = Σ_{M∈O} (p(M) − m_O)²
-- (`orbit-discrepancy`). With w_O = F̂(O)β(O) this is the algebraic step
-- of the orbit-averaged character-square discrepancy: averaging a law over
-- a group replaces each character expectation p(M) by m_O.
-- Related: `Algebra.LagrangeIdentity.weighted-variance`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.OrbitVariance {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
open import Data.Integer.Base using (+_)

private
  Σ-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
  Σ-cong {n} {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

  Σ-+ : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i + g i) ≈ sum f + sum g
  Σ-+ f g = CM.∑-distrib-+ f g

  Σ-const : ∀ k (y : Carrier) → sum {k} (λ _ → y) ≈ (k × 1#) * y
  Σ-const ℕ.zero y = sym (zeroˡ y)
  Σ-const (ℕ.suc k) y = trans (+-congˡ (Σ-const k y)) (solve 2 (λ y t → y :+ t :* y := (con (+ 1) :+ t) :* y) refl y (k × 1#))

variance : ∀ {k} (x : Fin k → Carrier) m → (k × 1#) * m ≈ sum x →
  sum (λ i → x i * x i) - (k × 1#) * (m * m) ≈ sum (λ i → (x i - m) * (x i - m))
variance {k} x m mean = sym (begin
  sum {k} (λ i → (x i - m) * (x i - m))
    ≈⟨ Σ-cong (λ i → solve 2 (λ a m → (a :- m) :* (a :- m) := a :* a :+ (:- (m :+ m) :* a :+ m :* m)) refl (x i) m) ⟩
  sum {k} (λ i → x i * x i + (- (m + m) * x i + m * m))
    ≈⟨ trans (Σ-+ (λ i → x i * x i) (λ i → - (m + m) * x i + m * m)) (+-congˡ (Σ-+ (λ i → - (m + m) * x i) (λ _ → m * m))) ⟩
  sum {k} (λ i → x i * x i) + (sum {k} (λ i → - (m + m) * x i) + sum {k} (λ _ → m * m))
    ≈⟨ +-congˡ (+-cong (trans (sym (*-distribˡ-sum (- (m + m)) x)) (*-congˡ (sym mean))) (Σ-const k (m * m))) ⟩
  sum {k} (λ i → x i * x i) + (- (m + m) * ((k × 1#) * m) + (k × 1#) * (m * m))
    ≈⟨ solve 3 (λ s m t → s :+ (:- (m :+ m) :* (t :* m) :+ t :* (m :* m)) := s :- t :* (m :* m)) refl (sum (λ i → x i * x i)) m (k × 1#) ⟩
  sum {k} (λ i → x i * x i) - (k × 1#) * (m * m) ∎)

open import Counting.Blocks using (Block)

-- Values p on Σ_O Fin |O|, orbit means m with |O|·m_O = Σ_{M∈O} p(M), and
-- orbit weights w.
orbit-discrepancy : ∀ {r} (size : Fin r → ℕ) (p : Block size → Carrier) (m w : Fin r → Carrier) →
  (∀ O → (size O × 1#) * m O ≈ sum (λ j → p (O , j))) →
  sum (λ O → sum (λ j → w O * (p (O , j) * p (O , j) - m O * m O))) ≈
  sum (λ O → w O * sum (λ j → (p (O , j) - m O) * (p (O , j) - m O)))
orbit-discrepancy size p m w mean = Σ-cong (λ O → begin
  sum (λ j → w O * (p (O , j) * p (O , j) - m O * m O))
    ≈⟨ *-distribˡ-sum (w O) (λ j → p (O , j) * p (O , j) - m O * m O) ⟨
  w O * sum (λ j → p (O , j) * p (O , j) - m O * m O)
    ≈⟨ *-congˡ (trans (Σ-+ (λ j → p (O , j) * p (O , j)) (λ _ → - (m O * m O))) (+-congˡ (trans (Σ-const (size O) _) (solve 2 (λ t y → t :* (:- y) := :- (t :* y)) refl (size O × 1#) (m O * m O))))) ⟩
  w O * (sum (λ j → p (O , j) * p (O , j)) - (size O × 1#) * (m O * m O))
    ≈⟨ *-congˡ (variance (λ j → p (O , j)) (m O) (mean O)) ⟩
  w O * sum (λ j → (p (O , j) - m O) * (p (O , j) - m O)) ∎)
