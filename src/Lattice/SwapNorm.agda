{-# OPTIONS --safe --without-K #-}
-- Projections onto a family with one more orthogonal vector.
--
-- Let c be an orthogonal family, x orthogonal to every cⱼ, and
-- μ = coefficient u x. Reducing u against (c, x) instead of c removes the
-- extra component μ·x:
--   ⟨reduce c u, w⟩ = ⟨reduce (c, x) u, w⟩ + μ·⟨x, w⟩            (`reduce-snoc`),
--   ⟨reduce c u, reduce c u⟩
--     = ⟨reduce (c, x) u, reduce (c, x) u⟩ + μ²·⟨x, x⟩           (`norm-snoc`).
-- In LLL, exchanging b_k and b_{k+1} replaces b*_k by the reduction of
-- b_{k+1} against b*_0, …, b*_{k−1}, that is b*_{k+1} + μ_{k+1,k}·b*_k, so
-- its squared length is ‖b*_{k+1}‖² + μ²_{k+1,k}‖b*_k‖² by `norm-snoc`. When
-- the Lovász condition fails this is below ¾‖b*_k‖², and the potential
-- ∏ det(Gram of prefixes) drops by that factor (`Exchange.exchange`,
-- `Exchange.lovasz-drop`).
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, "Factoring
-- polynomials with rational coefficients", Math. Ann. 261 (1982),
-- 515–534, §1.
open import Algebra.Bundles using (CommutativeRing)
import Lattice.GramSchmidt as GS
module Lattice.SwapNorm {r ℓ} (R : CommutativeRing r ℓ) (D : GS.Division R)
  {v} {V : Set v} (F : GS.Form R V) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; inject₁; fromℕ)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; sum-init-last)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_)
open GS R using (View; view; old; new; snoc; snoc-old; snoc-new)
open GS.Form F
open GS.Orthogonalize R D F hiding (μ)

module _ (aniso : Anisotropic) {k} (c : Fin k → V) (orth : Orthogonal c) (x : V)
  (x⊥c : ∀ l → ⟨ c l , x ⟩ ≈ 0#) where

  private
    c′ : Fin (suc k) → V
    c′ = snoc c x

    orth′ : Orthogonal c′
    orth′ i j ne with view i | view j
    ... | old p | old q = E.subst₂ (λ s t → ⟨ s , t ⟩ ≈ 0#) (E.sym (snoc-old c x p)) (E.sym (snoc-old c x q))
                            (orth p q (λ e → ne (E.cong inject₁ e)))
    ... | old p | new = E.subst₂ (λ s t → ⟨ s , t ⟩ ≈ 0#) (E.sym (snoc-old c x p)) (E.sym (snoc-new c x)) (x⊥c p)
    ... | new | old q = E.subst₂ (λ s t → ⟨ s , t ⟩ ≈ 0#) (E.sym (snoc-new c x)) (E.sym (snoc-old c x q))
                          (trans (symmetric _ _) (x⊥c q))
    ... | new | new = ⊥-elim (ne E.refl)

  module _ (u : V) where

    μ : Carrier
    μ = coefficient u x

    ρ r′ : V
    ρ = reduce c u
    r′ = reduce c′ u

    reduce-snoc : ∀ w → ⟨ ρ , w ⟩ ≈ ⟨ r′ , w ⟩ + μ * ⟨ x , w ⟩
    reduce-snoc w = begin
      ⟨ ρ , w ⟩
        ≈⟨ subtract _ _ _ ⟩
      ⟨ u , w ⟩ - ⟨ vsum (λ j → coefficient u (c j) ⊙ c j) , w ⟩
        ≈⟨ +-congˡ (-‿cong (trans (vsum-form (λ j → coefficient u (c j) ⊙ c j) w) (sum-cong-≋ {k} (λ j → scale (coefficient u (c j)) (c j) w)))) ⟩
      ⟨ u , w ⟩ - S
        ≈⟨ solve 3 (λ a s t → a :- s := (a :- (s :+ t)) :+ t) refl ⟨ u , w ⟩ S (μ * ⟨ x , w ⟩) ⟩
      (⟨ u , w ⟩ - (S + μ * ⟨ x , w ⟩)) + μ * ⟨ x , w ⟩
        ≈⟨ +-congʳ (+-congˡ (-‿cong (sym S′))) ⟩
      (⟨ u , w ⟩ - ⟨ vsum (λ j → coefficient u (c′ j) ⊙ c′ j) , w ⟩) + μ * ⟨ x , w ⟩
        ≈⟨ +-congʳ (sym (subtract _ _ _)) ⟩
      ⟨ r′ , w ⟩ + μ * ⟨ x , w ⟩ ∎
      where
      S = sum (λ j → coefficient u (c j) * ⟨ c j , w ⟩)
      T : Fin (suc k) → Carrier
      T j = coefficient u (c′ j) * ⟨ c′ j , w ⟩
      S′ : ⟨ vsum (λ j → coefficient u (c′ j) ⊙ c′ j) , w ⟩ ≈ S + μ * ⟨ x , w ⟩
      S′ = begin
        ⟨ vsum (λ j → coefficient u (c′ j) ⊙ c′ j) , w ⟩
          ≈⟨ trans (vsum-form (λ j → coefficient u (c′ j) ⊙ c′ j) w) (sum-cong-≋ {suc k} (λ j → scale (coefficient u (c′ j)) (c′ j) w)) ⟩
        sum T
          ≈⟨ sum-init-last T ⟩
        sum (λ j → T (inject₁ j)) + T (fromℕ k)
          ≈⟨ +-cong (sum-cong-≋ {k} (λ j → reflexive (E.cong (λ t → coefficient u t * ⟨ t , w ⟩) (snoc-old c x j))))
                    (reflexive (E.cong (λ t → coefficient u t * ⟨ t , w ⟩) (snoc-new c x))) ⟩
        S + μ * ⟨ x , w ⟩ ∎

    norm-snoc : ⟨ ρ , ρ ⟩ ≈ ⟨ r′ , r′ ⟩ + μ * μ * ⟨ x , x ⟩
    norm-snoc = begin
      ⟨ ρ , ρ ⟩
        ≈⟨ reduce-snoc ρ ⟩
      ⟨ r′ , ρ ⟩ + μ * ⟨ x , ρ ⟩
        ≈⟨ +-cong (trans (symmetric r′ ρ) (reduce-snoc r′)) (*-congˡ (trans (symmetric x ρ) (reduce-snoc x))) ⟩
      (⟨ r′ , r′ ⟩ + μ * ⟨ x , r′ ⟩) + μ * (⟨ r′ , x ⟩ + μ * ⟨ x , x ⟩)
        ≈⟨ +-cong (+-congˡ (*-congˡ (trans (symmetric x r′) r′⊥x))) (*-congˡ (+-congʳ r′⊥x)) ⟩
      (⟨ r′ , r′ ⟩ + μ * 0#) + μ * (0# + μ * ⟨ x , x ⟩)
        ≈⟨ solve 4 (λ a m q z → (a :+ m :* z) :+ m :* (z :+ m :* q) := a :+ m :* m :* q :+ m :* z :+ m :* z) refl ⟨ r′ , r′ ⟩ μ ⟨ x , x ⟩ 0# ⟩
      ⟨ r′ , r′ ⟩ + μ * μ * ⟨ x , x ⟩ + μ * 0# + μ * 0#
        ≈⟨ trans (+-cong (+-congˡ (zeroʳ μ)) (zeroʳ μ)) (trans (+-identityʳ _) (+-identityʳ _)) ⟩
      ⟨ r′ , r′ ⟩ + μ * μ * ⟨ x , x ⟩ ∎
      where
      r′⊥x : ⟨ r′ , x ⟩ ≈ 0#
      r′⊥x = E.subst (λ t → ⟨ r′ , t ⟩ ≈ 0#) (snoc-new c x) (reduce-orthogonal aniso c′ orth′ u (fromℕ k))

------------------------------------------------------------------------
-- The LLL exchange.

module Exchange (aniso : Anisotropic) {k} (a : Fin k → V) (p q : V) where
  -- star = b*₀ … b*_{k−1} of a; x = b*_k for the next vector p; the
  -- exchange replaces x by reduce star q.
  private
    star = gram-schmidt a
    x = reduce star p
    x⊥ : ∀ l → ⟨ star l , x ⟩ ≈ 0#
    x⊥ l = trans (symmetric _ _) (reduce-orthogonal aniso star (orthogonal aniso a) p l)

  -- ‖new b*_k‖² = ‖old b*_{k+1}‖² + μ²·‖old b*_k‖².
  exchange : ⟨ reduce star q , reduce star q ⟩
           ≈ ⟨ reduce (snoc star x) q , reduce (snoc star x) q ⟩ + coefficient q x * coefficient q x * ⟨ x , x ⟩
  exchange = norm-snoc aniso star (orthogonal aniso a) x x⊥ q

  -- If the Lovász condition fails with parameter δ,
  -- ‖old b*_{k+1}‖² + μ²‖old b*_k‖² ≤ δ‖old b*_k‖², the new b*_k is short.
  module _ {ℓ′} (_≤_ : Carrier → Carrier → Set ℓ′) (≤-resp : ∀ {a b c} → a ≈ b → b ≤ c → a ≤ c) (δ : Carrier) where
    lovasz-drop : (⟨ reduce (snoc star x) q , reduce (snoc star x) q ⟩ + coefficient q x * coefficient q x * ⟨ x , x ⟩) ≤ (δ * ⟨ x , x ⟩) →
                  ⟨ reduce star q , reduce star q ⟩ ≤ (δ * ⟨ x , x ⟩)
    lovasz-drop = ≤-resp exchange
