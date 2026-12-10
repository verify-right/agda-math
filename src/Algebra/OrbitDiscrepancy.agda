{-# OPTIONS --safe --without-K #-}
-- Replacing values by orbit means changes weighted squares by the orbit variances.
--
-- Index set Fin N (masks M) is partitioned by an orbit map o : Fin N → Fin K.
-- Values p(M) have orbit means m(O): Σ_{M : o M = O} (p(M) − m(O)) = 0
-- (`Centred`). For orbit weights g(O) (e.g. F̂(O)·β(O)),
--   Σ_M g(o M)·(p(M)² − m(o M)²) = Σ_M g(o M)·(p(M) − m(o M))²
-- (`orbit-discrepancy`), i.e. = Σ_O g(O)·D_O with
-- D_O = Σ_{M ∈ O} (p(M) − m_O)². Proof: p² − m² = (p − m)² + 2m(p − m),
-- and the cross terms vanish orbit by orbit after regrouping
-- (`regroup`). Applied with p(M) = E χ_M(A) for independent A, A′ and an
-- independent noise E with character expectation β, this is the
-- discrepancy identity
--   E F(A ⊕ A′ ⊕ E) − E F(Ā ⊕ Ā′ ⊕ E) = Σ_O F̂(O)·β(O)·D_O,
-- once character expectations multiply under independent XOR (agda-hqc
-- `HQC.NoiseCharacters`). No bound on the right side follows: the
-- coefficients F̂(O)β(O) have both signs.
-- Source: HQC joint-Walsh handoff (q66-missing-reports/hqc-joint-walsh),
--   "Exact identity"; elementary.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.OrbitDiscrepancy {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (does; yes; no)
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; ∑-comm; ∑-distrib-+)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_)
open import Relation.Binary.Reasoning.Setoid setoid

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

private
  -- Σ_O [a = O]·h(O) = h(a).
  point : ∀ {K} (a : Fin K) (h : Fin K → Carrier) → sum (λ O → [ does (a ≟ O) ] * h O) ≈ h a
  point {suc K} F.zero h = trans (+-cong (*-identityˡ _) (trans (sum-cong-≋ {K} (λ O → zeroˡ _)) (sum-replicate-zero K))) (+-identityʳ _)
    where open import Algebra.Properties.Semiring.Sum semiring using (sum-replicate-zero)
  point {suc K} (F.suc a) h = trans (+-cong (zeroˡ _) (trans (sum-cong-≋ {K} (λ O → *-congʳ (reflexive (PE.cong [_] (suc-eq a O))))) (point a (λ O → h (F.suc O))))) (+-identityˡ _)
    where
    suc-eq : ∀ {k} (a b : Fin k) → does (F.suc a ≟ F.suc b) PE.≡ does (a ≟ b)
    suc-eq a b with a ≟ b
    ... | yes _ = PE.refl
    ... | no _ = PE.refl

module _ {N K : ℕ} (o : Fin N → Fin K) (p : Fin N → Carrier) (m : Fin K → Carrier) where

  Centred : Set ℓ
  Centred = ∀ O → sum (λ M → [ does (o M ≟ O) ] * (p M - m O)) ≈ 0#

  -- Σ_M f(M) = Σ_O Σ_{M : o M = O} f(M).
  regroup : (f : Fin N → Carrier) → sum f ≈ sum (λ O → sum (λ M → [ does (o M ≟ O) ] * f M))
  regroup f = trans (sum-cong-≋ {N} (λ M → sym (point (o M) (λ _ → f M))))
    (trans (∑-comm {N} {K} (λ M O → [ does (o M ≟ O) ] * f M)) refl)

  orbit-discrepancy : Centred → (g : Fin K → Carrier) →
    sum (λ M → g (o M) * (p M * p M - m (o M) * m (o M)))
      ≈ sum (λ M → g (o M) * ((p M - m (o M)) * (p M - m (o M))))
  orbit-discrepancy centred g = begin
    sum (λ M → g (o M) * (p M * p M - m (o M) * m (o M)))
      ≈⟨ sum-cong-≋ {N} (λ M → solve 3 (λ g x y → g :* (x :* x :- y :* y) := g :* ((x :- y) :* (x :- y)) :+ (g :* (y :+ y)) :* (x :- y)) refl (g (o M)) (p M) (m (o M))) ⟩
    sum (λ M → sq M + cross M)
      ≈⟨ ∑-distrib-+ {N} sq cross ⟩
    sum sq + sum cross
      ≈⟨ +-congˡ cross-zero ⟩
    sum sq + 0#
      ≈⟨ +-identityʳ _ ⟩
    sum sq ∎
    where
    sq = λ M → g (o M) * ((p M - m (o M)) * (p M - m (o M)))
    cross = λ M → (g (o M) * (m (o M) + m (o M))) * (p M - m (o M))
    cross-zero : sum cross ≈ 0#
    cross-zero = trans (regroup cross)
      (trans (sum-cong-≋ {K} (λ O → trans (sum-cong-≋ {N} (λ M → on-orbit O M))
          (trans (sym (*-distribˡ-sum {N} (g O * (m O + m O)) (λ M → [ does (o M ≟ O) ] * (p M - m O))))
            (trans (*-congˡ (centred O)) (zeroʳ _)))))
        (sum-replicate-zero K))
      where
      open import Algebra.Properties.Semiring.Sum semiring using (sum-replicate-zero)
      -- On the orbit O the weight is constant.
      on-orbit : ∀ O M → [ does (o M ≟ O) ] * cross M ≈ (g O * (m O + m O)) * ([ does (o M ≟ O) ] * (p M - m O))
      on-orbit O M with o M ≟ O
      ... | yes PE.refl = trans (*-identityˡ _) (sym (*-congˡ (*-identityˡ _)))
      ... | no _ = trans (zeroˡ _) (sym (trans (*-congˡ (zeroˡ _)) (zeroʳ _)))
