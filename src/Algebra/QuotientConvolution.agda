{-# OPTIONS --safe --without-K #-}
-- Pushforward along a group homomorphism commutes with convolution.
--
-- G is enumerated as Fin N with operations ⊕, ⊖ such that
-- (z ⊖ y) ⊕ y = z and z ↦ z ⊖ y permutes G (`shift`); H is enumerated as
-- Fin M with ⊕′, ⊖′ where a ⊕′ b = c iff a = c ⊖′ b (`move`). For a map
-- π : G → H with π(u ⊕ y) = π u ⊕′ π y, the pushforward of f is
-- (π f)(a) = Σ_{z : π z = a} f z (`push`), and
--   π(p * q) = (π p) * (π q),
-- i.e. (π(p * q))(c) = Σ_b (π q)(b)·(π p)(c ⊖′ b) (`push-conv`), where
-- (p * q)(z) = Σ_y q(y)·p(z ⊖ y). Any commutative ring of weights works.
-- So the law of π(X + Y) for independent X, Y is computed in the quotient.
-- Source: pfr 33488bf, PFR/Kullback.lean,
--   `IndepFun.real_map_add_singleton_eq_sum`; PFR/Fibring.lean (fibring
--   over a homomorphism). Elementary finite counterpart.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (does)
open import Data.Fin.Properties using (_≟_)
import Algebra.Properties.Semiring.Sum as Sum
module Algebra.QuotientConvolution {c ℓ} (R : CommutativeRing c ℓ)
  {N : ℕ} (_⊕_ _⊖_ : Fin N → Fin N → Fin N) (cancel : ∀ z y → (z ⊖ y) ⊕ y ≡ z)
  (shift : ∀ y (f : Fin N → CommutativeRing.Carrier R) →
     CommutativeRing._≈_ R (Sum.sum (CommutativeRing.semiring R) (λ z → f (z ⊖ y))) (Sum.sum (CommutativeRing.semiring R) f))
  {M : ℕ} (_⊕′_ _⊖′_ : Fin M → Fin M → Fin M) (move : ∀ a b c → does (a ⊕′ b ≟ c) ≡ does (a ≟ c ⊖′ b))
  (π : Fin N → Fin M) (hom : ∀ u y → π (u ⊕ y) ≡ π u ⊕′ π y) where

open CommutativeRing R
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-comm)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
open import Relation.Binary.Reasoning.Setoid setoid

import Probability.FibreSum commutativeSemiring as FibreSum
open FibreSum public using ([_])

conv : ∀ {K} → (Fin K → Fin K → Fin K) → (Fin K → Carrier) → (Fin K → Carrier) → Fin K → Carrier
conv _⊖ₖ_ p q z = sum (λ y → q y * p (z ⊖ₖ y))

push : (Fin N → Carrier) → Fin M → Carrier
push = FibreSum.push π

private
  Σ-scaleˡ : ∀ {n} a (f : Fin n → Carrier) → sum (λ i → a * f i) ≈ a * sum f
  Σ-scaleˡ {n} a f = sym (*-distribˡ-sum {n} a f)

  -- Σ_z [π z = c]·p(z ⊖ y) = (π p)(c ⊖′ π y).
  inner : ∀ p c y → sum (λ z → [ does (π z ≟ c) ] * p (z ⊖ y)) ≈ push p (c ⊖′ π y)
  inner p c y = begin
    sum (λ z → [ does (π z ≟ c) ] * p (z ⊖ y))
      ≈⟨ sum-cong-≋ {N} (λ z → *-congʳ (reflexive (PE.cong (λ u → [ does (π u ≟ c) ]) (PE.sym (cancel z y))))) ⟩
    sum (λ z → [ does (π ((z ⊖ y) ⊕ y) ≟ c) ] * p (z ⊖ y))
      ≈⟨ shift y (λ u → [ does (π (u ⊕ y) ≟ c) ] * p u) ⟩
    sum (λ u → [ does (π (u ⊕ y) ≟ c) ] * p u)
      ≈⟨ sum-cong-≋ {N} (λ u → *-congʳ (reflexive (PE.cong [_] (PE.trans (PE.cong (λ v → does (v ≟ c)) (hom u y)) (move (π u) (π y) c))))) ⟩
    push p (c ⊖′ π y) ∎

push-conv : ∀ p q c → push (conv _⊖_ p q) c ≈ conv _⊖′_ (push p) (push q) c
push-conv p q c = begin
  sum (λ z → [ does (π z ≟ c) ] * sum (λ y → q y * p (z ⊖ y)))
    ≈⟨ sum-cong-≋ {N} (λ z → trans (sym (Σ-scaleˡ {N} _ _)) (sum-cong-≋ {N} (λ y → solve 3 (λ a b d → a :* (b :* d) := b :* (a :* d)) refl _ (q y) _))) ⟩
  sum (λ z → sum (λ y → q y * ([ does (π z ≟ c) ] * p (z ⊖ y))))
    ≈⟨ ∑-comm {N} {N} _ ⟩
  sum (λ y → sum (λ z → q y * ([ does (π z ≟ c) ] * p (z ⊖ y))))
    ≈⟨ sum-cong-≋ {N} (λ y → trans (Σ-scaleˡ {N} (q y) _) (*-congˡ (inner p c y))) ⟩
  sum (λ y → q y * push p (c ⊖′ π y))
    ≈⟨ FibreSum.regroup π q (λ b → push p (c ⊖′ b)) ⟨
  sum (λ b → push q b * push p (c ⊖′ b)) ∎

-- Pushforward preserves total mass: Σ_a (π f)(a) = Σ_z f(z). With
-- f = p²/q this is the fibre regrouping of D₂(p‖q).
push-total : ∀ f → sum (push f) ≈ sum f
push-total = FibreSum.push-total π

-- Pushforward is linear.
push-+ : ∀ f g a → push (λ z → f z + g z) a ≈ push f a + push g a
push-+ = FibreSum.push-+ π

push-* : ∀ r f a → push (λ z → r * f z) a ≈ r * push f a
push-* = FibreSum.push-* π

-- The pushforward of the point mass at z is the point mass at π z.
push-point : ∀ z a → push (λ w → [ does (w ≟ z) ]) a ≈ [ does (π z ≟ a) ]
push-point = FibreSum.push-point π
