{-# OPTIONS --safe --without-K #-}
-- The input vectors in the Gram–Schmidt basis.
--
-- With L the unitriangular matrix of Gram–Schmidt coefficients,
--   L(i, j) = μᵢⱼ (j < i),   L(i, i) = 1,   L(i, j) = 0 (j > i),
-- every input vector satisfies bᵢ = Σⱼ L(i, j)·b*ⱼ, stated through the form:
--   ⟨bᵢ, w⟩ = Σⱼ L(i, j)·⟨b*ⱼ, w⟩   for every w                  (`expand`).
-- Proof: induction on the length of the family; for the last vector this
-- is the definition b*ₖ = bₖ − Σ_{j<k} μₖⱼ b*ⱼ, read backwards.
-- This is the factorization B = L·B* behind det(Gram) = ∏ ‖b*ⱼ‖².
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, "Factoring
-- polynomials with rational coefficients", Math. Ann. 261 (1982),
-- 515–534, §1.
open import Algebra.Bundles using (CommutativeRing)
import Lattice.GramSchmidt as GS
module Lattice.GramExpansion {r ℓ} (R : CommutativeRing r ℓ) (D : GS.Division R)
  {v} {V : Set v} (F : GS.Form R V) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base as ℕ
open import Data.Fin.Base using (Fin; zero; suc; inject₁; fromℕ; toℕ; _<_)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; sum-init-last)
open import Relation.Binary.Reasoning.Setoid setoid
open import Counting.Finite using (does-⇔)
open GS R using (View; view; old; new; snoc-old; snoc-new; sum-zero)
open GS.Form F
open GS.Orthogonalize R D F

L : ∀ {k} → (Fin k → V) → Fin k → Fin k → Carrier
L b i j = if does (j FP.<? i) then μ b i j else (if does (i FP.≟ j) then 1# else 0#)

private
  pick-yes : ∀ {p} {P : Set p} (d : Dec P) {x y : Carrier} → P → (if does d then x else y) E.≡ x
  pick-yes (yes _) _ = E.refl
  pick-yes (no ¬p) p = ⊥-elim (¬p p)

  pick-no : ∀ {p} {P : Set p} (d : Dec P) {x y : Carrier} → ¬ P → (if does d then x else y) E.≡ y
  pick-no (yes p) ¬p = ⊥-elim (¬p p)
  pick-no (no _) _ = E.refl

  inject-< : ∀ {k} {i j : Fin k} → inject₁ j < inject₁ i → j < i
  inject-< {i = i} {j} = E.subst₂ ℕ._<_ (FP.toℕ-inject₁ j) (FP.toℕ-inject₁ i)

  <-inject : ∀ {k} {i j : Fin k} → j < i → inject₁ j < inject₁ i
  <-inject {i = i} {j} = E.subst₂ ℕ._<_ (E.sym (FP.toℕ-inject₁ j)) (E.sym (FP.toℕ-inject₁ i))

  last-< : ∀ {k} (j : Fin k) → inject₁ j < fromℕ k
  last-< {k} j = E.subst₂ ℕ._<_ (E.sym (FP.toℕ-inject₁ j)) (E.sym (FP.toℕ-fromℕ k)) (FP.toℕ<n j)

  not-<-last : ∀ {k} (i : Fin (suc k)) → ¬ fromℕ k < i
  not-<-last {k} i lt = ℕP.<-irrefl E.refl (ℕP.<-≤-trans lt (E.subst (toℕ i ℕ.≤_) (E.sym (FP.toℕ-fromℕ k)) (ℕP.≤-pred (FP.toℕ<n i))))
    where import Data.Nat.Properties as ℕP

  irrefl : ∀ {k} (i : Fin k) → ¬ i < i
  irrefl i = ℕP.<-irrefl E.refl
    where import Data.Nat.Properties as ℕP

expand : ∀ {k} (b : Fin k → V) i w → ⟨ b i , w ⟩ ≈ sum (λ j → L b i j * ⟨ gram-schmidt b j , w ⟩)
expand {zero} b () w
expand {suc k} b i w with view i
... | new = begin
  ⟨ u , w ⟩
    ≈⟨ split ⟩
  ⟨ reduce star u , w ⟩ + sum (λ j → c j * ⟨ star j , w ⟩)
    ≈⟨ +-comm _ _ ⟩
  sum (λ j → c j * ⟨ star j , w ⟩) + ⟨ reduce star u , w ⟩
    ≈⟨ +-cong (sum-cong-≋ {k} (λ j → sym (old-term j))) (sym new-term) ⟩
  sum (λ j → T (inject₁ j)) + T (fromℕ k)
    ≈⟨ sum-init-last T ⟨
  sum T ∎
  where
  b′ = λ j → b (inject₁ j)
  star = gram-schmidt b′
  u = b (fromℕ k)
  c = λ j → coefficient u (star j)
  T = λ j → L b (fromℕ k) j * ⟨ gram-schmidt b j , w ⟩
  split : ⟨ u , w ⟩ ≈ ⟨ reduce star u , w ⟩ + sum (λ j → c j * ⟨ star j , w ⟩)
  split = begin
    ⟨ u , w ⟩
      ≈⟨ solve-sub ⟨ u , w ⟩ ⟨ vsum (λ j → c j ⊙ star j) , w ⟩ ⟩
    (⟨ u , w ⟩ - ⟨ vsum (λ j → c j ⊙ star j) , w ⟩) + ⟨ vsum (λ j → c j ⊙ star j) , w ⟩
      ≈⟨ +-cong (sym (subtract _ _ _)) (trans (vsum-form (λ j → c j ⊙ star j) w) (sum-cong-≋ {k} (λ j → scale _ _ _))) ⟩
    ⟨ reduce star u , w ⟩ + sum (λ j → c j * ⟨ star j , w ⟩) ∎
    where
    solve-sub : ∀ a s → a ≈ (a - s) + s
    solve-sub a s = sym (trans (+-assoc a (- s) s) (trans (+-congˡ (-‿inverseˡ s)) (+-identityʳ a)))
  old-term : ∀ j → T (inject₁ j) ≈ c j * ⟨ star j , w ⟩
  old-term j = *-cong (reflexive (E.trans (pick-yes (inject₁ j FP.<? fromℕ k) (last-< j))
                                  (E.cong (coefficient u) (snoc-old star _ j))))
                      (reflexive (E.cong (λ t → ⟨ t , w ⟩) (snoc-old star _ j)))
  new-term : T (fromℕ k) ≈ ⟨ reduce star u , w ⟩
  new-term = trans (*-cong (reflexive (E.trans (pick-no (fromℕ k FP.<? fromℕ k) (irrefl (fromℕ k))) (pick-yes (fromℕ k FP.≟ fromℕ k) E.refl)))
                           (reflexive (E.cong (λ t → ⟨ t , w ⟩) (snoc-new star _))))
                   (*-identityˡ _)
... | old x = begin
  ⟨ b (inject₁ x) , w ⟩
    ≈⟨ expand b′ x w ⟩
  sum (λ j → L b′ x j * ⟨ star j , w ⟩)
    ≈⟨ sym (+-identityʳ _) ⟩
  sum (λ j → L b′ x j * ⟨ star j , w ⟩) + 0#
    ≈⟨ +-cong (sum-cong-≋ {k} (λ j → sym (old-term j))) (sym last-term) ⟩
  sum (λ j → T (inject₁ j)) + T (fromℕ k)
    ≈⟨ sum-init-last T ⟨
  sum T ∎
  where
  b′ = λ j → b (inject₁ j)
  star = gram-schmidt b′
  T = λ j → L b (inject₁ x) j * ⟨ gram-schmidt b j , w ⟩
  same-L : ∀ j → L b (inject₁ x) (inject₁ j) E.≡ L b′ x j
  same-L j = E.trans
    (E.cong₂ (λ t m → if t then m else (if does (inject₁ x FP.≟ inject₁ j) then 1# else 0#))
      (does-⇔ inject-< <-inject (inject₁ j FP.<? inject₁ x) (j FP.<? x))
      (E.cong (coefficient (b (inject₁ x))) (snoc-old star _ j)))
    (E.cong (λ t → if does (j FP.<? x) then μ b′ x j else (if t then 1# else 0#))
      (does-⇔ FP.inject₁-injective (E.cong inject₁) (inject₁ x FP.≟ inject₁ j) (x FP.≟ j)))
  old-term : ∀ j → T (inject₁ j) ≈ L b′ x j * ⟨ star j , w ⟩
  old-term j = *-cong (reflexive (same-L j)) (reflexive (E.cong (λ t → ⟨ t , w ⟩) (snoc-old star _ j)))
  last-term : T (fromℕ k) ≈ 0#
  last-term = trans (*-congʳ (reflexive (E.trans (pick-no (fromℕ k FP.<? inject₁ x) (not-<-last (inject₁ x)))
                                          (pick-no (inject₁ x FP.≟ fromℕ k) (λ e → FP.fromℕ≢inject₁ (E.sym e))))))
                    (zeroˡ _)
