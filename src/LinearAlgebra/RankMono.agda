{-# OPTIONS --safe --without-K #-}
-- Rank does not increase under row combinations, over a finite field.
--
-- For matrices with n columns over a field on Fin q: if ker S ⊆ ker G then
-- nullity S ≤ nullity G (`nullity-mono`). Proof by counting: the kernels
-- have q^nullity elements (`KernelCount.kernel-count`), counting is
-- monotone under inclusion (`#-mono`), and q ≥ 2 makes q^a ≤ q^b imply
-- a ≤ b. With rank + nullity = n this gives rank G ≤ rank S whenever the
-- rows of G are combinations of the rows of S (`rank-factor`, using
-- `Factorization.factor-kernel`), in particular rank(M·A) ≤ rank A
-- (`rank-product`).
-- Constructive finite-field counterpart of Mathlib
--   `Matrix.rank_mul_le_right` (Mathlib/Data/Matrix/Rank.lean); listed in
--   the OpenAI math (pinned 2c4c41b) rank queue,
--   lean/OAI/NumberTheory/Transcendence/Shared/Rank.lean.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankMono {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_; _^_; _+_; z≤n; s≤s)
open import Data.Nat.Properties hiding (_≟_)
open import Data.Fin.Base as Fin using ()
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_)
open import Data.Vec.Functional using () renaming (_∷_ to cons)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.KernelCount isField inverse using (Σrow; #; kernel?; kernel-count)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor-kernel; comb)

private
  sum-mono : ∀ k {f g : Fin k → ℕ} → (∀ i → f i ≤ g i) → sum {k} f ≤ sum {k} g
  sum-mono zero le = z≤n
  sum-mono (suc k) le = +-mono-≤ (le Fin.zero) (sum-mono k (λ i → le (Fin.suc i)))

  Σrow-mono : ∀ {n} {f g : Row n → ℕ} → (∀ x → f x ≤ g x) → Σrow f ≤ Σrow g
  Σrow-mono {zero} le = le _
  Σrow-mono {suc n} le = sum-mono q (λ a → Σrow-mono (λ y → le (cons a y)))

  two≤q : 2 ≤ q
  two≤q = go 𝟙 𝟘 nontrivial
    where
    go : ∀ {k} (a b : Fin k) → a ≢ b → 2 ≤ k
    go {suc zero} Fin.zero Fin.zero ne = ⊥-elim (ne refl)
    go {suc (suc _)} _ _ _ = s≤s (s≤s z≤n)

  power-cancel : ∀ a b → q ^ a ≤ q ^ b → a ≤ b
  power-cancel a b le with a ≤? b
  ... | yes a≤b = a≤b
  ... | no a≰b = ⊥-elim (<-irrefl refl (<-≤-trans step (≤-trans (^-monoʳ-≤ q {{nz}} (≰⇒> a≰b)) le)))
    where
    nz : ℕ.NonZero q
    nz = ℕ.>-nonZero (≤-trans (s≤s z≤n) two≤q)
    step : q ^ b < q ^ suc b
    step = subst (q ^ b <_) (*-comm (q ^ b) q) (m<m*n (q ^ b) q {{m^n≢0 q b {{nz}}}} two≤q)

#-mono : ∀ {n} {P Q : Row n → Set} (P? : ∀ x → Dec (P x)) (Q? : ∀ x → Dec (Q x)) → (∀ x → P x → Q x) → # P? ≤ # Q?
#-mono P? Q? inc = Σrow-mono one
  where
  one : ∀ x → (if does (P? x) then 1 else 0) ≤ (if does (Q? x) then 1 else 0)
  one x with P? x | Q? x
  ... | yes p | yes _ = s≤s z≤n
  ... | yes p | no ¬q = ⊥-elim (¬q (inc x p))
  ... | no _ | yes _ = z≤n
  ... | no _ | no _ = z≤n

nullity-mono : ∀ {r p n} (S : Matrix r n) (G : Matrix p n) → (∀ v → Kernel S v → Kernel G v) →
  Solve.nullity S ≤ Solve.nullity G
nullity-mono S G inc = power-cancel _ _
  (subst₂′ (kernel-count S) (kernel-count G) (#-mono (kernel? S) (kernel? G) inc))
  where
  subst₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → a ≤ b → c ≤ d
  subst₂′ refl refl le = le

rank-factor : ∀ {r p n} (S : Matrix r n) (G : Matrix p n) → Factors G S → Solve.rank G ≤ Solve.rank S
rank-factor S G F = +-cancelʳ-≤ (Solve.nullity S) (Solve.rank G) (Solve.rank S)
  (≤-trans (+-monoʳ-≤ (Solve.rank G) (nullity-mono S G (factor-kernel S G F)))
           (≤-reflexive (trans (Solve.rank-nullity G) (sym (Solve.rank-nullity S)))))

-- rank(M·A) ≤ rank A.
rank-product : ∀ {p r n} (M : Matrix p r) (A : Matrix r n) → Solve.rank (λ i j → comb (M i) A j) ≤ Solve.rank A
rank-product M A = rank-factor A _ (M , λ i j → refl)
