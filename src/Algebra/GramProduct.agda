{-# OPTIONS --safe --without-K #-}
-- Entrywise products of Gram matrices have explicit Gram factors.
--
-- For vectors uᵢ ∈ R^A and vᵢ ∈ R^B (i < n) over a commutative ring,
--   ⟨uᵢ, uⱼ⟩·⟨vᵢ, vⱼ⟩ = ⟨uᵢ ⊗ vᵢ, uⱼ ⊗ vⱼ⟩
--                    = Σ_{a,b} (uᵢ[a]vᵢ[b])(uⱼ[a]vⱼ[b])        (`gram-product`).
-- Hence the quadratic form of the entrywise product is a sum of squares,
--   Σ_{i,j} cᵢcⱼ⟨uᵢ,uⱼ⟩⟨vᵢ,vⱼ⟩ = Σ_{a,b} (Σᵢ cᵢuᵢ[a]vᵢ[b])²    (`schur`),
-- and is nonnegative in an ordered ring with nonnegative squares
-- (`schur-nonneg`): the Schur product theorem with explicit Gram vectors,
-- no spectral theory. Iterating covers finitely many factors.
-- Source: riemann-hypothesis 0238554e06aa2f729492dc42ee84ac9d552fa472,
--   src/New/Spanning/MainTerm/SieveSystem.lean, `New.posSemidef_prod_mul`
--   (constructive counterpart with explicit Gram factors).
open import Algebra.Bundles using (CommutativeRing)
import Probability.Order
module Algebra.GramProduct {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; ∑-comm)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
open import Relation.Binary.Reasoning.Setoid setoid

inner : ∀ {k} → (Fin k → Carrier) → (Fin k → Carrier) → Carrier
inner x y = sum (λ a → x a * y a)

private
  -- (Σ_a f a)(Σ_b g b) = Σ_a Σ_b f a g b.
  product-sum : ∀ {A B} (f : Fin A → Carrier) (g : Fin B → Carrier) → sum f * sum g ≈ sum (λ a → sum (λ b → f a * g b))
  product-sum {A} {B} f g = trans (*-comm (sum f) (sum g)) (trans (*-distribˡ-sum {A} (sum g) f)
    (sum-cong-≋ {A} (λ a → trans (*-comm (sum g) (f a)) (*-distribˡ-sum {B} (f a) g))))

gram-product : ∀ {A B} (ui uj : Fin A → Carrier) (vi vj : Fin B → Carrier) →
  inner ui uj * inner vi vj ≈ sum (λ a → sum (λ b → (ui a * vi b) * (uj a * vj b)))
gram-product {A} {B} ui uj vi vj = trans (product-sum {A} {B} (λ a → ui a * uj a) (λ b → vi b * vj b))
  (sum-cong-≋ {A} (λ a → sum-cong-≋ {B} (λ b → solve 4 (λ x y z w → (x :* y) :* (z :* w) := (x :* z) :* (y :* w)) refl (ui a) (uj a) (vi b) (vj b))))

module _ {n A B : ℕ} (u : Fin n → Fin A → Carrier) (v : Fin n → Fin B → Carrier) (c : Fin n → Carrier) where

  -- Σᵢ cᵢ uᵢ[a] vᵢ[b].
  component : Fin A → Fin B → Carrier
  component a b = sum (λ i → c i * (u i a * v i b))

  schur : sum (λ i → sum (λ j → c i * c j * (inner (u i) (u j) * inner (v i) (v j))))
        ≈ sum (λ a → sum (λ b → component a b * component a b))
  schur = begin
    sum (λ i → sum (λ j → c i * c j * (inner (u i) (u j) * inner (v i) (v j))))
      ≈⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {n} (λ j → trans (*-congˡ (gram-product (u i) (u j) (v i) (v j)))
           (trans (*-distribˡ-sum {A} _ _) (sum-cong-≋ {A} (λ a → *-distribˡ-sum {B} _ _))))) ⟩
    sum (λ i → sum (λ j → sum (λ a → sum (λ b → c i * c j * ((u i a * v i b) * (u j a * v j b))))))
      ≈⟨ sum-cong-≋ {n} (λ i → ∑-comm {n} {A} _) ⟩
    sum (λ i → sum (λ a → sum (λ j → sum (λ b → c i * c j * ((u i a * v i b) * (u j a * v j b))))))
      ≈⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {A} (λ a → ∑-comm {n} {B} _)) ⟩
    sum (λ i → sum (λ a → sum (λ b → sum (λ j → c i * c j * ((u i a * v i b) * (u j a * v j b))))))
      ≈⟨ ∑-comm {n} {A} _ ⟩
    sum (λ a → sum (λ i → sum (λ b → sum (λ j → c i * c j * ((u i a * v i b) * (u j a * v j b))))))
      ≈⟨ sum-cong-≋ {A} (λ a → ∑-comm {n} {B} _) ⟩
    sum (λ a → sum (λ b → sum (λ i → sum (λ j → c i * c j * ((u i a * v i b) * (u j a * v j b))))))
      ≈⟨ sum-cong-≋ {A} (λ a → sum-cong-≋ {B} (λ b → sym (square a b))) ⟩
    sum (λ a → sum (λ b → component a b * component a b)) ∎
    where
    square : ∀ a b → component a b * component a b ≈ sum (λ i → sum (λ j → c i * c j * ((u i a * v i b) * (u j a * v j b))))
    square a b = trans (product-sum {n} {n} (λ i → c i * (u i a * v i b)) (λ j → c j * (u j a * v j b))) (sum-cong-≋ {n} (λ i → sum-cong-≋ {n} (λ j →
      solve 6 (λ ci x y cj z w → (ci :* (x :* y)) :* (cj :* (z :* w)) := ci :* cj :* ((x :* y) :* (z :* w))) refl (c i) (u i a) (v i b) (c j) (u j a) (v j b))))

module _ {ℓ′} (O : Probability.Order.Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : ∀ x → Probability.Order.Ordered._≤_ O 0# (x * x)) where
  open Probability.Order.Ordered O
  open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
  open Properties O using (≤-refl)

  private
    sum-nonneg : ∀ {k} {f : Fin k → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
    sum-nonneg {zero} h = ≤-refl
    sum-nonneg {suc k} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h Fin.zero) (sum-nonneg (λ i → h (Fin.suc i))))
      where import Data.Fin.Base as Fin

  schur-nonneg : ∀ {n A B} (u : Fin n → Fin A → Carrier) (v : Fin n → Fin B → Carrier) (c : Fin n → Carrier) →
    0# ≤ sum (λ i → sum (λ j → c i * c j * (inner (u i) (u j) * inner (v i) (v j))))
  schur-nonneg u v c = ≤-trans (sum-nonneg (λ a → sum-nonneg (λ b → square-nonneg (component u v c a b)))) (≤-reflexive (sym (schur u v c)))
