{-# OPTIONS --safe --without-K #-}
-- Counting a subset through a parametrization.
--
-- X and U are enumerated finite types (`Counting.Finite.Finite`), X with
-- decidable equality. A map φ : U → X onto a decidable subset S, with an
-- inverse ψ on S (ψ (φ u) = u, and φ (ψ x) = x for x ∈ S), lets every
-- count over S be computed over U:
--   #{x : S x ∧ T x} = #{u : T (φ u)}                    (`parametrized`).
-- Proof: Σ_u [φ u = x] = [S x] (`hits`), so
--   Σ_x [S x][T x] = Σ_x Σ_u [φ u = x][T x] = Σ_u [T (φ u)].
-- Used for uniform laws conditioned on a linear system, where φ is the
-- kernel parametrization u ↦ x₀ + N u (`LinearAlgebra.ConditionalAffine`).
module Counting.Parametrized where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.Definitions using () renaming (Decidable to Decidable₂)
open import Relation.Binary.PropositionalEquality
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (Inverse)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Counting.Finite using (Finite; size; to; from; strictlyInverseˡ; strictlyInverseʳ; count; indicator)

private
  ind : Bool → ℕ
  ind = indicator

  -- Σ_{i < n} [i = j] = 1.
  point-sum : ∀ {n} (j : Fin n) (g : Fin n → ℕ) → sum {n} (λ i → ind (does (i FP.≟ j)) * g i) ≡ g j
  point-sum {suc n} F.zero g = trans (cong₂ _+_ (ℕP.*-identityˡ (g F.zero) ) (trans (sum-cong-≋ {n} (λ i → refl)) (zeros n)))
    (ℕP.+-identityʳ _)
    where
    zeros : ∀ k → sum {k} (λ _ → 0) ≡ 0
    zeros zero = refl
    zeros (suc k) = zeros k
    -- (F.suc i ≟ F.zero) is `no` by computation
  point-sum {suc n} (F.suc j) g = trans (cong₂ _+_ refl (trans (sum-cong-≋ {n} (λ i → cong (λ b → ind b * g (F.suc i)) (suc-eq i j))) (point-sum j (λ i → g (F.suc i))))) refl
    where
    suc-eq : ∀ {n} (i j : Fin n) → does (F.suc i FP.≟ F.suc j) ≡ does (i FP.≟ j)
    suc-eq i j with i FP.≟ j
    ... | yes refl = refl
    ... | no _ = refl

module _ {X U : Set} (EX : Finite X) (EU : Finite U) (_≟_ : Decidable₂ {A = X} _≡_)
  {s} {S : Pred X s} (S? : Decidable S) (φ : U → X) (ψ : X → U)
  (inside : ∀ u → S (φ u)) (ψφ : ∀ u → ψ (φ u) ≡ u) (φψ : ∀ x → S x → φ (ψ x) ≡ x) where

  private
    -- Weighted point sums on an enumerated type.
    point : ∀ {Y : Set} (E : Finite Y) (_≟′_ : Decidable₂ {A = Y} _≡_) (y : Y) (g : Y → ℕ) →
      sum {size E} (λ i → ind (does (to E i ≟′ y)) * g (to E i)) ≡ g y
    point E _≟′_ y g = trans (sum-cong-≋ {size E} (λ i → step i (to E i ≟′ y) (i FP.≟ from E y)))
      (trans (point-sum (from E y) (λ i → g (to E i))) (cong g (strictlyInverseˡ E y)))
      where
      step : ∀ i (d : Dec (to E i ≡ y)) (d′ : Dec (i ≡ from E y)) → ind (does d) * g (to E i) ≡ ind (does d′) * g (to E i)
      step i (yes _) (yes _) = refl
      step i (no _) (no _) = refl
      step i (yes e) (no ne) = ⊥-elim (ne (trans (sym (strictlyInverseʳ E i)) (cong (from E) e)))
      step i (no ne) (yes refl) = ⊥-elim (ne (strictlyInverseˡ E y))

    -- Σ_u [φ u = x] = [S x].
    hits : ∀ x → sum {size EU} (λ k → ind (does (φ (to EU k) ≟ x))) ≡ ind (does (S? x))
    hits x with S? x
    ... | yes sx = trans (sum-cong-≋ {size EU} (λ k → trans (iff (to EU k)) (sym (ℕP.*-identityʳ _))))
          (point EU UEq (ψ x) (λ _ → 1))
      where
      UEq : Decidable₂ {A = U} _≡_
      UEq u v with φ u ≟ φ v
      ... | yes e = yes (trans (sym (ψφ u)) (trans (cong ψ e) (ψφ v)))
      ... | no ne = no (λ e → ne (cong φ e))
      iff : ∀ u → ind (does (φ u ≟ x)) ≡ ind (does (UEq u (ψ x)))
      iff u with φ u ≟ x | UEq u (ψ x)
      ... | yes _ | yes _ = refl
      ... | no _ | no _ = refl
      ... | yes e | no ne = ⊥-elim (ne (trans (sym (ψφ u)) (cong ψ e)))
      ... | no ne | yes refl = ⊥-elim (ne (φψ x sx))
    ... | no ¬sx = zero-sum (λ k → none (to EU k))
      where
      none : ∀ u → ind (does (φ u ≟ x)) ≡ 0
      none u with φ u ≟ x
      ... | yes refl = ⊥-elim (¬sx (inside u))
      ... | no _ = refl
      zero-sum : ∀ {n} {f : Fin n → ℕ} → (∀ i → f i ≡ 0) → sum {n} f ≡ 0
      zero-sum {zero} _ = refl
      zero-sum {suc n} z = trans (cong₂ _+_ (z F.zero) (zero-sum (λ i → z (F.suc i)))) refl

  parametrized : ∀ {t} {T : Pred X t} (T? : Decidable T) →
    count EX (λ x → S? x ×? T? x) ≡ count EU (λ u → T? (φ u))
  parametrized T? = begin
    sum {size EX} (λ i → ind (does (S? (x i) ×? T? (x i))))
      ≡⟨ sum-cong-≋ {size EX} (λ i → split (S? (x i)) (T? (x i))) ⟩
    sum {size EX} (λ i → ind (does (S? (x i))) * ind (does (T? (x i))))
      ≡⟨ sum-cong-≋ {size EX} (λ i → cong (_* ind (does (T? (x i)))) (sym (hits (x i)))) ⟩
    sum {size EX} (λ i → sum {size EU} (λ k → ind (does (φ (u k) ≟ x i))) * ind (does (T? (x i))))
      ≡⟨ sum-cong-≋ {size EX} (λ i → Algebra.Properties.Semiring.Sum.*-distribʳ-sum ℕP.+-*-semiring {size EU} (ind (does (T? (x i)))) _) ⟩
    sum {size EX} (λ i → sum {size EU} (λ k → ind (does (φ (u k) ≟ x i)) * ind (does (T? (x i)))))
      ≡⟨ ∑-comm {size EX} {size EU} (λ i k → ind (does (φ (u k) ≟ x i)) * ind (does (T? (x i)))) ⟩
    sum {size EU} (λ k → sum {size EX} (λ i → ind (does (φ (u k) ≟ x i)) * ind (does (T? (x i)))))
      ≡⟨ sum-cong-≋ {size EU} (λ k → trans (sum-cong-≋ {size EX} (λ i → cong (λ b → ind b * _) (sym-eq (φ (u k)) (x i))))
           (point EX _≟_ (φ (u k)) (λ y → ind (does (T? y))))) ⟩
    sum {size EU} (λ k → ind (does (T? (φ (u k))))) ∎
    where
    open ≡-Reasoning
    import Algebra.Properties.Semiring.Sum
    x = to EX
    u = to EU
    split : ∀ {a b} {A : Set a} {B : Set b} (d : Dec A) (e : Dec B) → ind (does (d ×? e)) ≡ ind (does d) * ind (does e)
    split (yes _) (yes _) = refl
    split (yes _) (no _) = refl
    split (no _) (yes _) = refl
    split (no _) (no _) = refl
    sym-eq : ∀ a b → does (a ≟ b) ≡ does (b ≟ a)
    sym-eq a b with a ≟ b | b ≟ a
    ... | yes _ | yes _ = refl
    ... | no _ | no _ = refl
    ... | yes e | no ne = ⊥-elim (ne (sym e))
    ... | no ne | yes e = ⊥-elim (ne (sym e))
