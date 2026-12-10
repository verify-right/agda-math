{-# OPTIONS --safe --without-K #-}
-- Uniform vectors conditioned on a linear system, seen through an affine map.
--
-- Let F be a finite field on Fin q, X uniform on Fⁿ, A an m×n matrix and
-- x₀ a solution of A·x = b (`LinearAlgebra.AffineSolve.decide`). The
-- solutions are x₀ + N·u for u ∈ F^nullity, where N is the kernel matrix
-- (`LinearAlgebra.EncodeLinear.matrix`). For a p×n matrix B and c ∈ Fᵖ,
--   #{x : A·x = b, T (c + B·x)} = #{u : T ((c + B·x₀) + (B·N)·u)}
-- for every decidable event T (`conditional`). So, conditioned on
-- A·X = b, the law of c + B·X is the law of the affine view
-- (c + B·x₀) + (B·N)·U of a uniform U: uniform on c + B·x₀ + B(ker A),
-- every reachable point with as many preimages as c + B·x₀ (`reachable`,
-- via `LinearAlgebra.AffineView.same-law`), namely |ker (B·N)| =
-- q^(nullity − rank (B·N)) (`LinearAlgebra.KernelCount`). B need not be
-- surjective. The sampler is u ↦ x₀ + N·u with uniform u (`sample`).
-- Source: ePrint 2026/2880, Section 5.1, Lemma 1 and Appendix D.5;
--   ePrint 2025/1085, Section 4.1, Theorem 4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ConditionalAffine {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_; all?)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution; module Fibre)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (matrix; encode-matrix; dot-dot)
open import LinearAlgebra.AffineView isField using (view; apply; same-law)
open import Counting.Finite using (vectors; count; count-bijection)
open import Counting.Parametrized using (parametrized)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; +-assoc)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong; ≡-dec)
open import Relation.Nullary using (Dec; does)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

module _ {m n p : ℕ} (M : Matrix m n) (b : Row m) (x₀ : Row n) (s₀ : Solution M b x₀)
  (B : Fin p → Row n) (c : Row p) where

  open Solve M using (nullity; e)
  open Fibre M b x₀ s₀ using (to; from; to-solution; from-to; to-from)

  -- The kernel matrix N and the composite B·N.
  N : Fin n → Row nullity
  N = matrix e

  BN : Fin p → Row nullity
  BN i k = dot (B i) (λ j → N j k)

  -- The offset c + B·x₀.
  offset : Row p
  offset i = c i + dot (B i) x₀

  solves : Vec (Fin q) n → Set
  solves x = Solution M b (lookup x)

  solves? : Decidable solves
  solves? x = all? (λ i → dot (M i) (lookup x) ≟ b i)

  -- The sampler: uniform coordinates u give x₀ + N·u.
  sample : Vec (Fin q) nullity → Vec (Fin q) n
  sample u = tabulate (to (lookup u))

  private
    unsample : Vec (Fin q) n → Vec (Fin q) nullity
    unsample x = tabulate (from (lookup x))

    inside : ∀ u → solves (sample u)
    inside u i = trans (dot-cong (M i) (lookup∘tabulate (to (lookup u)))) (to-solution (lookup u) i)

    back : ∀ u → unsample (sample u) ≡ u
    back u = trans (tabulate-cong (λ k → trans (project-cong e (λ j → cong (_+ _) (lookup∘tabulate (to (lookup u)) j)) k)
      (from-to (lookup u) k))) (tabulate∘lookup u)

    forth : ∀ x → solves x → sample (unsample x) ≡ x
    forth x s = trans (tabulate-cong (λ j → trans (cong (_ +_) (trans (encode-matrix e _ j)
        (trans (dot-cong (N j) (lookup∘tabulate (from (lookup x))))
          (sym (encode-matrix e (from (lookup x)) j)))))
      (to-from (lookup x) s j))) (tabulate∘lookup x)

    -- c + B·(x₀ + N·u) = (c + B·x₀) + (B·N)·u.
    image : ∀ u → view c B (sample u) ≡ view offset BN u
    image u = tabulate-cong (λ i → trans (cong (c i +_) (trans
        (sum-cong-≋ (λ j → cong (B i j *_) (trans (lookup∘tabulate (to (lookup u)) j)
          (cong (x₀ j +_) (encode-matrix e (lookup u) j)))))
        (trans (dot-+ʳ (B i) x₀ (λ j → dot (N j) (lookup u)))
          (cong (dot (B i) x₀ +_) (dot-dot (B i) N (lookup u))))))
      (sym (+-assoc (c i) _ _)))
      where
      dot-+ʳ : ∀ {k} (r x y : Row k) → dot r (λ j → x j + y j) ≡ dot r x + dot r y
      dot-+ʳ {k} r x y = trans (sum-cong-≋ {k} (λ j → CommutativeRing.distribˡ Field (r j) (x j) (y j))) (∑-distrib-+ {k} _ _)

  conditional : ∀ {t} {T : Pred (Vec (Fin q) p) t} (T? : Decidable T) →
    count (vectors q n) (λ x → solves? x ×? T? (view c B x)) ≡ count (vectors q nullity) (λ u → T? (view offset BN u))
  conditional T? = trans (parametrized (vectors q n) (vectors q nullity) (≡-dec _≟_) solves? sample unsample inside back forth
      (λ x → T? (view c B x)))
    (count-bijection (vectors q nullity) (λ u → T? (view c B (sample u))) (λ u → T? (view offset BN u)) (λ u → u) (λ u → u) (λ _ → refl) (λ _ → refl) (λ u → cong (λ v → does (T? v)) (image u)))

  -- Every point offset + B·N·d has as many conditional preimages as the offset.
  reachable : ∀ (d : Row nullity) {t} {T : Pred (Vec (Fin q) p) t} (T? : Decidable T) →
    count (vectors q nullity) (λ u → T? (view offset BN u)) ≡ count (vectors q nullity) (λ u → T? (view (λ i → offset i + dot (BN i) d) BN u))
  reachable d T? = same-law BN offset d T?
