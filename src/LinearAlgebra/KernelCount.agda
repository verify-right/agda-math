{-# OPTIONS --safe --without-K #-}
-- The number of solutions of Hx = 0 over a finite field: q^(n − rank).
--
-- F is a field on Fin q (propositional equality, explicit inverses). For
-- an m × n matrix H, the kernel has exactly q^nullity elements, where
-- nullity = n − rank is the number of free columns found by
-- `LinearAlgebra.Elimination.eliminate` (`kernel-count`). Counting runs
-- over the coordinates (`Σrow`): a free column multiplies the count by q,
-- a pivot column is determined by the later ones (`fits-count`).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/New/Spanning/SecondMoment/PositiveType.lean counts kernels
--   of matrices over 𝔽_q (`New.card_le_card_filter_vecMul_eq_zero`,
--   related); Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/FieldTheory/Finiteness.lean, `Module.card_eq_pow_finrank`, with
--   Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean,
--   `LinearMap.finrank_range_add_finrank_ker` (rank–nullity; related). Generalizes agda-qec 50aa807
--   `LinearAlgebra.Binary.Kernel` (𝔽₂ parametrization) to counts over 𝔽_q.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KernelCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using ()
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import Function.Bundles using (_⇔_; module Equivalence; mk⇔)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Relation.Binary.PropositionalEquality
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import LinearAlgebra.Elimination isField _≟_ inverse

------------------------------------------------------------------------
-- Sums over all vectors

Σrow : ∀ {n} → (Row n → ℕ) → ℕ
Σrow {zero} f = f (λ ())
Σrow {suc n} f = sum {q} (λ a → Σrow (λ y → f (cons a y)))

private
  Σrow-cong : ∀ {n} {f g : Row n → ℕ} → (∀ x → f x ≡ g x) → Σrow f ≡ Σrow g
  Σrow-cong {zero} e = e _
  Σrow-cong {suc n} e = sum-cong-≋ {q} (λ a → Σrow-cong (λ y → e (cons a y)))

  Σrow-+ : ∀ {n} (f g : Row n → ℕ) → Σrow (λ x → f x + g x) ≡ Σrow f + Σrow g
  Σrow-+ {zero} f g = refl
  Σrow-+ {suc n} f g = trans (sum-cong-≋ {q} (λ a → Σrow-+ {n} (λ y → f (cons a y)) (λ y → g (cons a y)))) (∑-distrib-+ {q} _ _)

  Σrow-zero : ∀ {n} → Σrow {n} (λ _ → 0) ≡ 0
  Σrow-zero {zero} = refl
  Σrow-zero {suc n} = trans (sum-cong-≋ {q} (λ a → Σrow-zero {n})) (zeros q)
    where
    zeros : ∀ k → sum {k} (λ _ → 0) ≡ 0
    zeros zero = refl
    zeros (suc k) = zeros k

  -- Σ_a Σ_y g a y = Σ_y Σ_a g a y.
  Σrow-swap : ∀ {n k} (g : Fin k → Row n → ℕ) → sum {k} (λ a → Σrow (g a)) ≡ Σrow (λ y → sum {k} (λ a → g a y))
  Σrow-swap {n} {k = zero} g = sym (Σrow-zero {n})
  Σrow-swap {n} {k = suc k} g = trans (cong (Σrow (g Fin.zero) +_) (Σrow-swap (λ a → g (Fin.suc a)))) (sym (Σrow-+ {n} (g Fin.zero) (λ y → sum {k} (λ a → g (Fin.suc a) y))))

  sum-const : ∀ k c → sum {k} (λ _ → c) ≡ k * c
  sum-const zero c = refl
  sum-const (suc k) c = cong (c +_) (sum-const k c)

  -- Exactly one a equals c.
  one-hit : ∀ {k} (c : Fin k) → sum {k} (λ a → if does (a ≟ c) then 1 else 0) ≡ 1
  one-hit {suc k} Fin.zero = cong suc (trans (sum-cong-≋ {k} (λ a → refl′ a)) (zeros′ k))
    where
    refl′ : ∀ {k} (a : Fin k) → (if does (Fin.suc a ≟ Fin.zero) then 1 else 0) ≡ 0
    refl′ a = refl
    zeros′ : ∀ k → sum {k} (λ _ → 0) ≡ 0
    zeros′ zero = refl
    zeros′ (suc k) = zeros′ k
  one-hit {suc k} (Fin.suc c) = trans (sum-cong-≋ {k} (λ a → step a)) (one-hit c)
    where
    step : ∀ a → (if does (Fin.suc a ≟ Fin.suc c) then 1 else 0) ≡ (if does (a ≟ c) then 1 else 0)
    step a with a ≟ c
    ... | yes refl = refl
    ... | no _ = refl

------------------------------------------------------------------------
-- Counting

# : ∀ {n} {P : Row n → Set} → (∀ x → Dec (P x)) → ℕ
# P? = Σrow (λ x → if does (P? x) then 1 else 0)

fits? : ∀ {n} (e : Echelon n) x → Dec (Fits e x)
fits? end x = yes tt
fits? (free e) x = fits? e (tail x)
fits? (pivot r e) x = (x Fin.zero ≟ dot r (tail x)) ×? fits? e (tail x)

kernel? : ∀ {m n} (H : Matrix m n) x → Dec (Kernel H x)
kernel? H x = all? (λ i → dot (H i) x ≟ 0#)
  where open import Algebra.Bundles using (CommutativeRing)
        open CommutativeRing Field using (0#)

#-cong : ∀ {n} {P Q : Row n → Set} (P? : ∀ x → Dec (P x)) (Q? : ∀ x → Dec (Q x)) → (∀ x → P x ⇔ Q x) → # P? ≡ # Q?
#-cong P? Q? e = Σrow-cong (λ x → same x)
  where
  same : ∀ x → (if does (P? x) then 1 else 0) ≡ (if does (Q? x) then 1 else 0)
  same x with P? x | Q? x
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes p | no ¬q = Data.Empty.⊥-elim (¬q (Equivalence.to (e x) p))
    where import Data.Empty
  ... | no ¬p | yes q′ = Data.Empty.⊥-elim (¬p (Equivalence.from (e x) q′))
    where import Data.Empty

fits-count : ∀ {n} (e : Echelon n) → # (fits? e) ≡ q ^ free-count e
fits-count end = refl
fits-count (free e) = trans (sum-cong-≋ {q} (λ a → fits-count e)) (trans (sum-const q _) refl)
fits-count (pivot r e) = begin
  sum {q} (λ a → Σrow (λ y → if does (fits? (pivot r e) (cons a y)) then 1 else 0))
    ≡⟨ sum-cong-≋ {q} (λ a → Σrow-cong (λ y → split a y)) ⟩
  sum {q} (λ a → Σrow (λ y → (if does (a ≟ dot r y) then 1 else 0) * (if does (fits? e y) then 1 else 0)))
    ≡⟨ Σrow-swap (λ a y → (if does (a ≟ dot r y) then 1 else 0) * (if does (fits? e y) then 1 else 0)) ⟩
  Σrow (λ y → sum {q} (λ a → (if does (a ≟ dot r y) then 1 else 0) * (if does (fits? e y) then 1 else 0)))
    ≡⟨ Σrow-cong (λ y → trans (sym (*-distribʳ-sum′ (if does (fits? e y) then 1 else 0) (λ a → if does (a ≟ dot r y) then 1 else 0)))
                              (trans (cong (_* (if does (fits? e y) then 1 else 0)) (one-hit (dot r y))) (ℕP.*-identityˡ _))) ⟩
  # (fits? e)
    ≡⟨ fits-count e ⟩
  q ^ free-count e ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  split : ∀ a y → (if does (fits? (pivot r e) (cons a y)) then 1 else 0) ≡ (if does (a ≟ dot r y) then 1 else 0) * (if does (fits? e y) then 1 else 0)
  split a y with a ≟ dot r y | fits? e y
  ... | yes _ | yes _ = refl
  ... | yes _ | no _ = refl
  ... | no _ | yes _ = refl
  ... | no _ | no _ = refl
  *-distribʳ-sum′ : ∀ {k} c (f : Fin k → ℕ) → sum {k} f * c ≡ sum {k} (λ a → f a * c)
  *-distribʳ-sum′ {zero} c f = refl
  *-distribʳ-sum′ {suc k} c f = trans (ℕP.*-distribʳ-+ c (f Fin.zero) _) (cong (f Fin.zero * c +_) (*-distribʳ-sum′ c (λ a → f (Fin.suc a))))

kernel-count : ∀ {m n} (H : Matrix m n) → # (kernel? H) ≡ q ^ Solve.nullity H
kernel-count H = trans (#-cong (kernel? H) (fits? (shape r)) (λ x → mk⇔ (forward r x) (backward r x))) (fits-count (shape r))
  where r = eliminate H
