{-# OPTIONS --safe --without-K #-}
-- Sums over Fin n split by an involution, and diagonal/off-diagonal splits.
--
-- Let σ be an involution of Fin n. Every x is a fixed point, the smaller
-- element of a pair {x, σx} (x < σx), or the larger one. Hence, in any
-- commutative monoid,
--   Σₓ f x = Σ_{σx = x} f x + Σ_{x < σx} (f x + f (σx))   (`sum-involution`)
-- and, with f = 1 in ℕ, n = #fixed points + 2·#pairs. For the negation
-- x ↦ −x on ℤ/n the fixed points are 0 and, for even n, n/2.
-- For double sums,
--   Σᵢ Σⱼ f i j = Σᵢ f i i + Σᵢ Σ_{j<i} (f i j + f j i)   (`sum-diagonal`).
-- These regroupings underlie the cancellation of character sums in pairs.
-- Provenance:
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/ZeroSide.lean, `sum_split`, `card_eq_onLine_add`
--   (generalization: any involution of Fin n instead of the functional
--   equation symmetry of zeros); zeta23/Zeta23/PrimeSideB/PP.lean,
--   `sum_sum_eq_diag_add_offdiag` (direct port over Fin n in a commutative
--   monoid instead of a Finset of ℕ in ℝ).
open import Algebra.Bundles using (CommutativeMonoid)
module Combinatorics.InvolutionSum {a ℓ} (M : CommutativeMonoid a ℓ) where

open CommutativeMonoid M renaming (_∙_ to _+_; ε to 0#; ∙-cong to +-cong; ∙-congˡ to +-congˡ; ∙-congʳ to +-congʳ;
  assoc to +-assoc; comm to +-comm; identityˡ to +-identityˡ; identityʳ to +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum M using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm; sum-permute)
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.Fin.Properties using (<-cmp; <-irrefl; <-asym)
open import Data.Fin.Permutation using (permutation)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ; suc)
open import Function.Base using (_∘_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Data.Empty using (⊥-elim)

-- Choose by comparing i with j: below, equal, above.
side : ∀ {n} → Fin n → Fin n → Carrier → Carrier → Carrier → Carrier
side i j p q r with <-cmp i j
... | tri< _ _ _ = p
... | tri≈ _ _ _ = q
... | tri> _ _ _ = r

-- Comparing the other way round swaps the outer choices.
side-swap : ∀ {n} (i j : Fin n) p q r → side i j p q r ≡ side j i r q p
side-swap i j p q r with <-cmp i j | <-cmp j i
... | tri< _ _ ¬c | tri< a′ _ _ = ⊥-elim (¬c a′)
... | tri< _ ¬b _ | tri≈ _ e _ = ⊥-elim (¬b (P.sym e))
... | tri< _ _ _ | tri> _ _ _ = P.refl
... | tri≈ _ _ ¬c | tri< a′ _ _ = ⊥-elim (¬c a′)
... | tri≈ _ _ _ | tri≈ _ _ _ = P.refl
... | tri≈ ¬a _ _ | tri> _ _ c′ = ⊥-elim (¬a c′)
... | tri> _ _ _ | tri< _ _ _ = P.refl
... | tri> _ ¬b _ | tri≈ _ e _ = ⊥-elim (¬b (P.sym e))
... | tri> ¬a _ _ | tri> _ _ c′ = ⊥-elim (¬a c′)

side-suc : ∀ {n} (i j : Fin n) p q r → side (suc i) (suc j) p q r ≡ side i j p q r
side-suc i j p q r with <-cmp i j
... | tri< _ _ _ = P.refl
... | tri≈ _ P.refl _ = P.refl
... | tri> _ _ _ = P.refl

side-cong : ∀ {n} (i j : Fin n) {p p′ q q′ r r′} → p ≈ p′ → q ≈ q′ → r ≈ r′ → side i j p q r ≈ side i j p′ q′ r′
side-cong i j ep eq er with <-cmp i j
... | tri< _ _ _ = ep
... | tri≈ _ _ _ = eq
... | tri> _ _ _ = er

-- Every value splits into its three pieces.
side-split : ∀ {n} (i j : Fin n) x → x ≈ side i j x 0# 0# + side i j 0# x 0# + side i j 0# 0# x
side-split i j x with <-cmp i j
... | tri< _ _ _ = sym (trans (+-identityʳ _) (+-identityʳ x))
... | tri≈ _ _ _ = sym (trans (+-identityʳ _) (+-identityˡ x))
... | tri> _ _ _ = sym (trans (+-congʳ (+-identityˡ 0#)) (+-identityˡ x))

side-+ : ∀ {n} (i j : Fin n) x y → side i j (x + y) 0# 0# ≈ side i j x 0# 0# + side i j y 0# 0#
side-+ i j x y with <-cmp i j
... | tri< _ _ _ = refl
... | tri≈ _ _ _ = sym (+-identityˡ 0#)
... | tri> _ _ _ = sym (+-identityˡ 0#)

------------------------------------------------------------------------
-- Involutions

module Involution {n} (σ : Fin n → Fin n) (invol : ∀ x → σ (σ x) ≡ x) where

  -- f on fixed points, 0 elsewhere.
  fixed : (Fin n → Carrier) → Fin n → Carrier
  fixed f x = side x (σ x) 0# (f x) 0#

  -- f x + f (σx) on the smaller element of each pair, 0 elsewhere.
  pairs : (Fin n → Carrier) → Fin n → Carrier
  pairs f x = side x (σ x) (f x + f (σ x)) 0# 0#

  sum-involution : ∀ f → sum f ≈ sum (fixed f) + sum (pairs f)
  sum-involution f = begin
    sum f                                       ≈⟨ sum-cong-≋ (λ x → side-split x (σ x) (f x)) ⟩
    sum (λ x → lower x + fixed f x + upper x)   ≈⟨ ∑-distrib-+ (λ x → lower x + fixed f x) upper ⟩
    sum (λ x → lower x + fixed f x) + sum upper ≈⟨ +-congʳ (∑-distrib-+ lower (fixed f)) ⟩
    (sum lower + sum (fixed f)) + sum upper     ≈⟨ +-congʳ (+-comm _ _) ⟩
    (sum (fixed f) + sum lower) + sum upper     ≈⟨ +-assoc _ _ _ ⟩
    sum (fixed f) + (sum lower + sum upper)     ≈⟨ +-congˡ (+-congˡ (sum-permute upper π)) ⟩
    sum (fixed f) + (sum lower + sum (upper ∘ σ)) ≈⟨ +-congˡ (+-congˡ (sum-cong-≋ flip)) ⟩
    sum (fixed f) + (sum lower + sum mirror)    ≈⟨ +-congˡ (sym (∑-distrib-+ lower mirror)) ⟩
    sum (fixed f) + sum (λ x → lower x + mirror x) ≈⟨ +-congˡ (sum-cong-≋ (λ x → sym (side-+ x (σ x) (f x) (f (σ x))))) ⟩
    sum (fixed f) + sum (pairs f)               ∎
    where
    lower upper mirror : Fin n → Carrier
    lower x = side x (σ x) (f x) 0# 0#
    upper x = side x (σ x) 0# 0# (f x)
    mirror x = side x (σ x) (f (σ x)) 0# 0#
    π = permutation σ σ invol invol
    flip : ∀ x → upper (σ x) ≈ mirror x
    flip x = reflexive (P.trans (P.cong (λ y → side (σ x) y 0# 0# (f (σ x))) (invol x))
                                (side-swap (σ x) x 0# 0# (f (σ x))))

------------------------------------------------------------------------
-- Diagonal and off-diagonal parts of a double sum

private
  sum-zero : ∀ m → sum {m} (λ _ → 0#) ≈ 0#
  sum-zero ℕ.zero = refl
  sum-zero (suc m) = trans (+-identityˡ _) (sum-zero m)

  -- Σⱼ [j = i] g j = g i.
  sum-diag : ∀ {n} (i : Fin n) (g : Fin n → Carrier) → sum (λ j → side j i 0# (g j) 0#) ≈ g i
  sum-diag {suc n} zero g = begin
    side {suc n} zero zero 0# (g zero) 0# + sum (λ j → side (suc j) zero 0# (g (suc j)) 0#)
      ≈⟨ +-congˡ rest ⟩
    g zero + 0#  ≈⟨ +-identityʳ _ ⟩
    g zero       ∎
    where
    rest : sum {n} (λ j → side (suc j) zero 0# (g (suc j)) 0#) ≈ 0#
    rest = sum-zero n
  sum-diag {suc n} (suc i) g = trans (+-identityˡ _)
    (trans (sum-cong-≋ (λ j → reflexive (side-suc j i 0# (g (suc j)) 0#))) (sum-diag i (g ∘ suc)))

sum-diagonal : ∀ {n} (f : Fin n → Fin n → Carrier) →
  sum (λ i → sum (λ j → f i j)) ≈ sum (λ i → f i i) + sum (λ i → sum (λ j → side j i (f i j + f j i) 0# 0#))
sum-diagonal {n} f = begin
  sum (λ i → sum (λ j → f i j))
    ≈⟨ sum-cong-≋ (λ i → sum-cong-≋ (λ j → side-split j i (f i j))) ⟩
  sum (λ i → sum (λ j → L i j + D i j + U i j))
    ≈⟨ sum-cong-≋ (λ i → trans (∑-distrib-+ (λ j → L i j + D i j) (U i)) (+-congʳ (∑-distrib-+ (L i) (D i)))) ⟩
  sum (λ i → sum (L i) + sum (D i) + sum (U i))
    ≈⟨ trans (∑-distrib-+ (λ i → sum (L i) + sum (D i)) (λ i → sum (U i))) (+-congʳ (∑-distrib-+ (λ i → sum (L i)) (λ i → sum (D i)))) ⟩
  ΣL + sum (λ i → sum (D i)) + ΣU
    ≈⟨ +-cong (+-congˡ (sum-cong-≋ (λ i → sum-diag i (f i)))) upper ⟩
  ΣL + sum (λ i → f i i) + ΣM
    ≈⟨ +-congʳ (+-comm _ _) ⟩
  sum (λ i → f i i) + ΣL + ΣM
    ≈⟨ +-assoc _ _ _ ⟩
  sum (λ i → f i i) + (ΣL + ΣM)
    ≈⟨ +-congˡ (sym (trans (sum-cong-≋ (λ i → trans (sum-cong-≋ (λ j → side-+ j i (f i j) (f j i))) (∑-distrib-+ (L i) (Mi i))))
                          (∑-distrib-+ (λ i → sum (L i)) (λ i → sum (Mi i))))) ⟩
  sum (λ i → f i i) + sum (λ i → sum (λ j → side j i (f i j + f j i) 0# 0#)) ∎
  where
  L D U Mi : Fin n → Fin n → Carrier
  L i j = side j i (f i j) 0# 0#
  D i j = side j i 0# (f i j) 0#
  U i j = side j i 0# 0# (f i j)
  Mi i j = side j i (f j i) 0# 0#
  ΣL = sum (λ i → sum (L i))
  ΣU = sum (λ i → sum (U i))
  ΣM = sum (λ i → sum (Mi i))
  upper : ΣU ≈ ΣM
  upper = trans (∑-comm U) (sum-cong-≋ (λ j → sum-cong-≋ (λ i → reflexive (side-swap j i 0# 0# (f i j)))))
