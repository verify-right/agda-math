{-# OPTIONS --safe --without-K #-}
-- Fibre sizes of a conditioned affine view.
--
-- In the setting of `LinearAlgebra.ConditionalAffine` (uniform X on Fⁿ
-- conditioned on A·X = b, observed through c + B·X), each reachable point
-- y = c + B·x₀ + (B·N)·d has exactly
--   q^nullity(B·N) = q^(n − rank A − rank (B·N))
-- conditional preimages (`fibre`). Proof: `conditional` moves the count to
-- kernel coordinates u; the translation u ↦ u − d (`AffineView.fibre-size`)
-- turns the event "= y" into B·N·u = 0; `KernelCount.kernel-count` counts
-- that kernel. The exponent identity is `Solve.rank-nullity` for A and B·N.
-- Source: ePrint 2026/2880, Section 5.1, Lemma 1; ePrint 2025/1085,
--   Section 4.1, Theorem 4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ConditionalFibre {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _^_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Properties using (_≟_; all?)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution)
open import LinearAlgebra.KernelCount isField inverse using (Σrow; #; kernel?; kernel-count)
open import LinearAlgebra.AffineView isField using (view; apply; fibre-size)
open import LinearAlgebra.ConditionalAffine isField inverse nontrivial
open import Counting.Finite using (Finite; vectors; count; count-bijection; count-cons; indicator)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≋)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; ≡-dec)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Unary using (Pred; Decidable)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

private
  -- Counts of equivalent decidable predicates agree.
  count-⇔ : ∀ {X} (E : Finite X) {a b} {P : Pred X a} {Q : Pred X b} (P? : Decidable P) (Q? : Decidable Q) →
    (∀ x → P x → Q x) → (∀ x → Q x → P x) → count E P? ≡ count E Q?
  count-⇔ E P? Q? to from = count-bijection E P? Q? (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl) same
    where
    same : ∀ x → does (P? x) ≡ does (Q? x)
    same x with P? x | Q? x
    ... | yes _ | yes _ = refl
    ... | no _ | no _ = refl
    ... | yes p | no ¬q = ⊥-elim (¬q (to x p))
    ... | no ¬p | yes q = ⊥-elim (¬p (from x q))

  -- Counting over vectors agrees with `KernelCount.Σrow` over rows.
  bridge : ∀ n {a} {P : Pred (Vec (Fin q) n) a} (P? : Decidable P) →
    count (vectors q n) P? ≡ Σrow (λ x → if does (P? (tabulate x)) then 1 else 0)
  bridge zero P? = ℕP.+-identityʳ _
  bridge (suc n) P? = trans (count-cons q n P?) (sum-cong-≋ {q} (λ a → bridge n (λ w → P? (a ∷ w))))

  kernel-vectors : ∀ {p k} (H : Matrix p k) → count (vectors q k) (λ v → kernel? H (lookup v)) ≡ q ^ Solve.nullity H
  kernel-vectors {k = k} H = trans (bridge k (λ v → kernel? H (lookup v)))
    (trans (Σrow-ind (λ x → same x (kernel? H (lookup (tabulate x))) (kernel? H x))) (kernel-count H))
    where
    Σrow-ind : ∀ {f g : Row k → _} → (∀ x → f x ≡ g x) → Σrow f ≡ Σrow g
    Σrow-ind {f} {g} e = go k f g e
      where
      go : ∀ n (f g : Row n → ℕ) → (∀ x → f x ≡ g x) → Σrow f ≡ Σrow g
      go zero f g e = e _
      go (suc n) f g e = sum-cong-≋ {q} (λ a → go n _ _ (λ y → e _))
    same : ∀ x (d : Dec (Kernel H (lookup (tabulate x)))) (d′ : Dec (Kernel H x)) →
      (if does d then 1 else 0) ≡ (if does d′ then 1 else 0)
    same x (yes _) (yes _) = refl
    same x (no _) (no _) = refl
    same x (yes kx) (no ¬k) = ⊥-elim (¬k (λ i → trans (dot-cong (H i) (λ j → sym (lookup∘tabulate x j))) (kx i)))
    same x (no ¬k) (yes kx) = ⊥-elim (¬k (λ i → trans (dot-cong (H i) (lookup∘tabulate x)) (kx i)))

  pointwise : ∀ {k} {f g : Row k} → tabulate f ≡ tabulate g → ∀ i → f i ≡ g i
  pointwise {f = f} {g} e i = trans (sym (lookup∘tabulate f i)) (trans (cong (λ v → lookup v i) e) (lookup∘tabulate g i))

-- Decidable equality of vectors.
_≟y_ : ∀ {k} (v w : Vec (Fin q) k) → Dec (v ≡ w)
_≟y_ = ≡-dec _≟_

module _ {m n p : ℕ} (M : Matrix m n) (b : Row m) (x₀ : Row n) (s₀ : Solution M b x₀)
  (B : Fin p → Row n) (c : Row p) where

  private
    nul = Solve.nullity M
    BN′ = BN M b x₀ s₀ B c
    off = offset M b x₀ s₀ B c

  -- y = offset + (B·N)·d.
  target : Row nul → Vec (Fin q) p
  target d = tabulate (λ i → off i + dot (BN′ i) d)

  fibre : ∀ (d : Row nul) →
    count (vectors q n) (λ x → solves? M b x₀ s₀ B c x ×? (view c B x ≟y target d)) ≡ q ^ Solve.nullity BN′
  fibre d = begin
    count (vectors q n) (λ x → solves? M b x₀ s₀ B c x ×? (view c B x ≟y target d))
      ≡⟨ conditional M b x₀ s₀ B c (λ v → v ≟y target d) ⟩
    count (vectors q nul) (λ u → view off BN′ u ≟y target d)
      ≡⟨ count-⇔ (vectors q nul) (λ u → view off BN′ u ≟y target d) (λ u → view shifted BN′ u ≟y zeros) to-zero from-zero ⟩
    count (vectors q nul) (λ u → view shifted BN′ u ≟y zeros)
      ≡⟨ fibre-size BN′ d (λ v → v ≟y zeros) ⟩
    count (vectors q nul) (λ u → view (λ _ → 0#) BN′ u ≟y zeros)
      ≡⟨ count-⇔ (vectors q nul) (λ u → view (λ _ → 0#) BN′ u ≟y zeros) (λ u → kernel? BN′ (lookup u)) to-kernel from-kernel ⟩
    count (vectors q nul) (λ u → kernel? BN′ (lookup u))
      ≡⟨ kernel-vectors BN′ ⟩
    q ^ Solve.nullity BN′ ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    zeros : Vec (Fin q) p
    zeros = tabulate (λ _ → 0#)
    shifted : Row p
    shifted i = - dot (BN′ i) d
    t : Row p
    t i = dot (BN′ i) d
    zero-at : ∀ i → lookup zeros i ≡ 0#
    zero-at i = lookup∘tabulate (λ _ → 0#) i
    to-zero : ∀ u → view off BN′ u ≡ target d → view shifted BN′ u ≡ zeros
    to-zero u e = tabulate-cong′ (λ i → trans (cong (- t i +_) (cancel i (pointwise e i))) (CommutativeRing.-‿inverseˡ Field (t i)))
      where
      cancel : ∀ i → off i + apply BN′ u i ≡ off i + t i → apply BN′ u i ≡ t i
      cancel i e′ = trans (solve 2 (λ a x → x := :- a :+ (a :+ x)) refl (off i) (apply BN′ u i))
        (trans (cong (- off i +_) e′) (solve 2 (λ a x → :- a :+ (a :+ x) := x) refl (off i) (t i)))
      tabulate-cong′ : ∀ {f : Row p} → (∀ i → f i ≡ 0#) → tabulate f ≡ zeros
      tabulate-cong′ {f} z = tabulate-cong z
    from-zero : ∀ u → view shifted BN′ u ≡ zeros → view off BN′ u ≡ target d
    from-zero u e = tabulate-cong (λ i → cong (off i +_) (trans
      (solve 2 (λ a x → x := (:- a :+ x) :+ a) refl (t i) (apply BN′ u i))
      (trans (cong (_+ t i) (pointwise e i)) (CommutativeRing.+-identityˡ Field (t i)))))
    to-kernel : ∀ u → view (λ _ → 0#) BN′ u ≡ zeros → Kernel BN′ (lookup u)
    to-kernel u e i = trans (sym (CommutativeRing.+-identityˡ Field _)) (pointwise e i)
    from-kernel : ∀ u → Kernel BN′ (lookup u) → view (λ _ → 0#) BN′ u ≡ zeros
    from-kernel u k = tabulate-cong (λ i → trans (CommutativeRing.+-identityˡ Field _) (k i))

-- The kernel count in the table-counting form of `Counting.Finite`.
kernel-count-vectors : ∀ {p k} (H : Matrix p k) → count (vectors q k) (λ v → kernel? H (lookup v)) ≡ q ^ Solve.nullity H
kernel-count-vectors = kernel-vectors
