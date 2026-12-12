{-# OPTIONS --safe --without-K #-}
-- The number of solutions of M·x = b over a finite field.
--
-- If x₀ solves M·x = b, then x ↦ x − x₀ maps the solutions onto the kernel
-- of M, so
--   #{x ∈ F_q^n : M·x = b} = q^(n − rank M)                       (`solution-count`),
-- by transport along the translation (`Counting.FunctionCount.countF-bijection`)
-- of the kernel count (`LinearAlgebra.KernelCount.kernel-count`, in table form
-- `LinearAlgebra.ConditionalFibre.kernel-count-vectors`). With
-- `LinearAlgebra.AffineSolve.decide` this gives the full dichotomy: 0 or
-- q^(n − rank M) solutions.
-- Reference: Lidl–Niederreiter, Finite Fields (1997), §6.1; standard
-- linear algebra (Lang, Linear Algebra, Ch. II).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SolutionCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_^_)
open import Data.Fin.Properties using (_≟_; all?)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution)
open import LinearAlgebra.KernelCount isField inverse using (kernel?)
open import LinearAlgebra.ConditionalFibre isField inverse nontrivial using (kernel-count-vectors)
open import Counting.FunctionCount using (countF; countF-bijection)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#; +-identityˡ; -‿inverseʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋; ∑-distrib-+)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Algebra.Properties.Ring as RingP

solution? : ∀ {m n} (M : Matrix m n) (b : Row m) x → Dec (Solution M b x)
solution? M b x = all? (λ i → dot (M i) x ≟ b i)

private
  dot-sub : ∀ {n} (r x y : Row n) → dot r (λ k → x k + - y k) ≡ dot r x + - dot r y
  dot-sub {n} r x y = trans (sum-cong-≋ {n} (λ k → solve 3 (λ a u v → a :* (u :+ :- v) := a :* u :+ :- (a :* v)) refl (r k) (x k) (y k)))
    (trans (∑-distrib-+ {n} (λ k → r k * x k) (λ k → - (r k * y k))) (cong (dot r x +_) (neg-sum (λ k → r k * y k))))
    where
    neg-sum : ∀ {m} (f : Fin m → Fin q) → sum (λ i → - f i) ≡ - sum f
    neg-sum {Data.Nat.Base.zero} f = sym (RingP.-0#≈0# (CommutativeRing.ring Field))
    neg-sum {Data.Nat.Base.suc m} f = trans (cong (- f Data.Fin.Base.zero +_) (neg-sum (λ i → f (Data.Fin.Base.suc i)))) (RingP.-‿+-comm (CommutativeRing.ring Field) (f Data.Fin.Base.zero) _)
      where import Data.Fin.Base
            import Data.Nat.Base

  dot-resp : ∀ {n} (r : Row n) {x y : Row n} → (∀ k → x k ≡ y k) → dot r x ≡ dot r y
  dot-resp r e = sum-cong-≋ (λ k → cong (_ *_) (e k))

  cancel : ∀ a b → a + - b ≡ 0# → a ≡ b
  cancel a b e = trans (solve 2 (λ a b → a := (a :+ :- b) :+ b) refl a b) (trans (cong (_+ b) e) (+-identityˡ b))

module _ {m n : ℕ} (M : Matrix m n) (b : Row m) (x₀ : Row n) (s₀ : Solution M b x₀) where

  solution-count : countF (solution? M b) ≡ q ^ Solve.nullity M
  solution-count = trans (countF-bijection (solution? M b) (kernel? M) sub add
      (λ e j → cong (_+ - x₀ j) (e j)) (λ e j → cong (_+ x₀ j) (e j))
      (λ y j → solve 2 (λ y a → (y :+ a) :+ :- a := y) refl (y j) (x₀ j))
      (λ x j → solve 2 (λ x a → (x :+ :- a) :+ a := x) refl (x j) (x₀ j))
      (λ e k i → trans (dot-resp (M i) (λ j → sym (e j))) (k i))
      (λ x s i → trans (dot-sub (M i) x x₀) (trans (cong₂ (λ u v → u + - v) (s i) (s₀ i)) (-‿inverseʳ (b i))))
      cancel′)
    (kernel-count-vectors M)
    where
    sub add : Row n → Row n
    sub x j = x j + - x₀ j
    add y j = y j + x₀ j
    cancel′ : ∀ x → (∀ i → dot (M i) (sub x) ≡ 0#) → ∀ i → dot (M i) x ≡ b i
    cancel′ x k i = trans (cancel (dot (M i) x) (dot (M i) x₀) (trans (sym (dot-sub (M i) x x₀)) (k i))) (s₀ i)
