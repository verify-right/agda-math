{-# OPTIONS --safe --without-K #-}
-- The entrywise (Schur) product of two Gram matrices is a Gram matrix.
--
-- For vectors u, u′ ∈ Rᵖ and v, v′ ∈ R^q over a commutative semiring,
--   ⟨u, u′⟩·⟨v, v′⟩ = Σ_{a,b} (u_a v_b)(u′_a v′_b)          (`gram-product`)
--   ⟨u ⊗ v, u′ ⊗ v′⟩ = ⟨u, u′⟩·⟨v, v′⟩                      (`tensor-dot`)
-- where (u ⊗ v)(combine a b) = u_a v_b. So for families uᵢ, vᵢ the matrix
-- ⟨uᵢ, uⱼ⟩⟨vᵢ, vⱼ⟩ is the Gram matrix of uᵢ ⊗ vᵢ; iterating covers any
-- finite number of factors. Over an ordered ring this gives the Schur
-- product theorem for Gram (explicitly factored) positive semidefinite
-- matrices without eigenvalues.
-- Provenance: leanprover-community/riemann-hypothesis
--   0238554e06aa2f729492dc42ee84ac9d552fa472,
--   src/New/Spanning/MainTerm/SieveSystem.lean, `New.posSemidef_prod_mul`
--   (constructive counterpart: explicit Gram factors instead of PosSemidef).
-- Related: `Matrix.KroneckerVec.vec-outer`.
open import Algebra.Bundles using (CommutativeSemiring)
module Algebra.GramProduct {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; combine; remQuot; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Ring.NaturalSolver R using (solve; _:=_; _:*_)

dot : ∀ {p} → (Fin p → Carrier) → (Fin p → Carrier) → Carrier
dot u u′ = sum (λ a → u a * u′ a)

tensor : ∀ {p q} → (Fin p → Carrier) → (Fin q → Carrier) → Fin (p ℕ.* q) → Carrier
tensor {p} {q} u v k = u (proj₁ (remQuot {p} q k)) * v (proj₂ (remQuot {p} q k))

private
  Σ-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
  Σ-cong {n} {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

  -- Σ_{k < a+b} f k = Σ_{i<a} f(i ↑ˡ b) + Σ_{j<b} f(a ↑ʳ j).
  sum-↑ : ∀ a b (f : Fin (a ℕ.+ b) → Carrier) → sum f ≈ sum (λ i → f (i ↑ˡ b)) + sum (λ j → f (a ↑ʳ j))
  sum-↑ ℕ.zero b f = sym (+-identityˡ _)
  sum-↑ (ℕ.suc a) b f = trans (+-congˡ (sum-↑ a b (λ k → f (Fin.suc k)))) (sym (+-assoc _ _ _))
    where import Data.Fin.Base as Fin

  -- Σ_{k < m·n} f k = Σ_{i<m} Σ_{j<n} f(combine i j).
  sum-combine : ∀ m n (f : Fin (m ℕ.* n) → Carrier) → sum f ≈ sum (λ i → sum (λ j → f (combine {m} {n} i j)))
  sum-combine ℕ.zero n f = refl
  sum-combine (ℕ.suc m) n f = trans (sum-↑ n (m ℕ.* n) f) (+-congˡ (sum-combine m n (λ k → f (n ↑ʳ k))))

gram-product : ∀ {p q} (u u′ : Fin p → Carrier) (v v′ : Fin q → Carrier) →
  dot u u′ * dot v v′ ≈ sum (λ a → sum (λ b → (u a * v b) * (u′ a * v′ b)))
gram-product u u′ v v′ = begin
  dot u u′ * dot v v′                                      ≈⟨ *-distribʳ-sum (dot v v′) (λ a → u a * u′ a) ⟩
  sum (λ a → u a * u′ a * dot v v′)                         ≈⟨ Σ-cong (λ a → *-distribˡ-sum (u a * u′ a) (λ b → v b * v′ b)) ⟩
  sum (λ a → sum (λ b → u a * u′ a * (v b * v′ b)))         ≈⟨ Σ-cong (λ a → Σ-cong (λ b → solve 4 (λ x x′ y y′ → x :* x′ :* (y :* y′) := (x :* y) :* (x′ :* y′)) refl (u a) (u′ a) (v b) (v′ b))) ⟩
  sum (λ a → sum (λ b → (u a * v b) * (u′ a * v′ b))) ∎

tensor-combine : ∀ {p q} (u : Fin p → Carrier) (v : Fin q → Carrier) a b → tensor u v (combine a b) ≡ u a * v b
tensor-combine {p} {q} u v a b = P.cong (λ x → u (proj₁ x) * v (proj₂ x)) (remQuot-combine {p} {q} a b)

tensor-dot : ∀ {p q} (u u′ : Fin p → Carrier) (v v′ : Fin q → Carrier) →
  dot (tensor u v) (tensor u′ v′) ≈ dot u u′ * dot v v′
tensor-dot {p} {q} u u′ v v′ = begin
  dot (tensor u v) (tensor u′ v′)
    ≈⟨ sum-combine p q (λ k → tensor u v k * tensor u′ v′ k) ⟩
  sum {p} (λ a → sum {q} (λ b → tensor u v (combine a b) * tensor u′ v′ (combine a b)))
    ≈⟨ Σ-cong {p} {λ a → sum (λ b → tensor u v (combine a b) * tensor u′ v′ (combine a b))} (λ a → Σ-cong {q} {λ b → tensor u v (combine a b) * tensor u′ v′ (combine a b)} (λ b → reflexive (P.cong₂ _*_ (tensor-combine u v a b) (tensor-combine u′ v′ a b)))) ⟩
  sum {p} (λ a → sum {q} (λ b → (u a * v b) * (u′ a * v′ b)))
    ≈⟨ gram-product u u′ v v′ ⟨
  dot u u′ * dot v v′ ∎
