{-# OPTIONS --safe --without-K #-}
-- Squared norm of an orbit-indexed tensor sum.
--
-- Let a finite group G (elements Fin g) act on Fin X, fix x ∈ Fin X and
-- vectors u_a ∈ Rᵖ (a ∈ G) whose Gram matrix depends only on a⁻¹b:
-- ⟨u_a, u_b⟩ = K(a⁻¹b). With one-hot vectors e_y,
--
--   ‖Σ_a e_{a·x} ⊗ u_a‖² = Σ_{a ∈ G} Σ_{s·x = x} K(s)  (= |G|·Σ_{s ∈ Stab x} K(s))
--                                                        (`stabilizer-sum`).
-- Both follow from `inner-sum-sum`: if ⟨u_a, v_b⟩ = f(a⁻¹b) then
-- ⟨Σ_a u_a, Σ_b v_b⟩ = Σ_{a ∈ G} Σ_s f(s), by substituting b = a·s.
-- Here ⟨e_{a·x} ⊗ u_a, e_{b·x} ⊗ u_b⟩ = [a⁻¹b·x = x]·K(a⁻¹b)
-- (`Algebra.GramProduct.tensor-dot`, and a cancels in a·x = b·x). Only the group laws used
-- below are assumed, as explicit equations on Fin g.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/New/Spanning/SecondMoment/PositiveType.lean,
--   `New.norm_sq_sum_tmul_eq_card_mul_sum` (constructive counterpart: given
--   Gram vectors over a commutative semiring instead of a Hilbert space).
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
module Algebra.StabilizerSum {c ℓ} (R : CommutativeSemiring c ℓ)
  {g X : ℕ} (_∙_ : Fin g → Fin g → Fin g) (inv : Fin g → Fin g)
  (cancelˡ : ∀ a s → inv a ∙ (a ∙ s) ≡ s) (cancelʳ : ∀ a b → a ∙ (inv a ∙ b) ≡ b)
  (act : Fin g → Fin X → Fin X) (act-∙ : ∀ a s y → act (a ∙ s) y ≡ act a (act s y))
  (act-inv : ∀ a y → act (inv a) (act a y) ≡ y) where

open CommutativeSemiring R
open import Data.Bool.Base using (if_then_else_)
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation using (permutation; _⟨$⟩ʳ_)
open import Relation.Nullary using (does)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Algebra.GramProduct R using (dot; tensor; tensor-dot)
open import Combinatorics.IndependentDraws R using (delta)
open import Counting.Finite using (does-⇔)

[_≟?_] : Fin X → Fin X → Carrier
[ y ≟? z ] = if does (y ≟ z) then 1# else 0#

-- One-hot vector e_y.
e : Fin X → Fin X → Carrier
e y z = [ z ≟? y ]

private
  Σ-cong : ∀ {n} {f h : Fin n → Carrier} → (∀ i → f i ≈ h i) → sum f ≈ sum h
  Σ-cong {n} {f} {h} eq = CM.sum-cong-≋ {n} {f} {h} eq

  -- dot is additive in each argument.
  dot-sumˡ : ∀ {n m} (w : Fin m → Fin n → Carrier) h → dot (λ i → sum (λ a → w a i)) h ≈ sum (λ a → dot (w a) h)
  dot-sumˡ {n} {m} w h = trans (Σ-cong (λ i → *-distribʳ-sum (h i) (λ a → w a i))) (CM.∑-comm {n} {m} (λ i a → w a i * h i))

  dot-comm : ∀ {n} (f h : Fin n → Carrier) → dot f h ≈ dot h f
  dot-comm f h = Σ-cong (λ i → *-comm (f i) (h i))

  -- Σ_b f(b) = Σ_s f(a·s).
  shift : ∀ a (f : Fin g → Carrier) → sum f ≈ sum (λ s → f (a ∙ s))
  shift a f = CM.sum-permute f (permutation (a ∙_) (inv a ∙_) (cancelʳ a) (cancelˡ a))

-- If ⟨u_a, v_b⟩ = f(a⁻¹b), then ⟨Σ_a u_a, Σ_b v_b⟩ = Σ_{a ∈ G} Σ_s f(s) (= |G|·Σ_s f(s)).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/New/Spanning/SecondMoment/PositiveType.lean,
--   `New.inner_sum_sum_eq_card_mul` (constructive counterpart over a commutative semiring).
inner-sum-sum : ∀ {p} (u v : Fin g → Fin p → Carrier) (f : Fin g → Carrier) → (∀ a b → dot (u a) (v b) ≈ f (inv a ∙ b)) →
  dot (λ i → sum (λ a → u a i)) (λ i → sum (λ b → v b i)) ≈ sum {g} (λ _ → sum f)
inner-sum-sum u v f h = trans (dot-sumˡ u V) (Σ-cong (λ a → trans (dot-comm (u a) V) (trans (dot-sumˡ v (u a))
  (trans (Σ-cong (λ b → trans (dot-comm (v b) (u a)) (h a b))) (trans (shift a (λ b → f (inv a ∙ b))) (Σ-cong (λ s → reflexive (P.cong f (cancelˡ a s)))))))))
  where V = λ i → sum (λ b → v b i)

module _ {p : ℕ} (u : Fin g → Fin p → Carrier) (K : Fin g → Carrier)
  (gram : ∀ a b → dot (u a) (u b) ≈ K (inv a ∙ b)) (x : Fin X) where

  W : Fin (X Data.Nat.Base.* p) → Carrier
  W i = sum (λ a → tensor (e (act a x)) (u a) i)

  private
    one-hot : ∀ y z → dot (e y) (e z) ≈ [ z ≟? y ]
    one-hot y z = trans (Σ-cong (λ k → *-comm [ k ≟? y ] [ k ≟? z ])) (delta z (λ k → [ k ≟? y ]))

    -- [a·(s·x) = a·x] = [s·x = x].
    cancel : ∀ a s → [ act a x ≟? act (a ∙ s) x ] ≈ [ act s x ≟? x ]
    cancel a s = reflexive (P.cong (λ b → if b then 1# else 0#) (does-⇔ to from (act a x ≟ act (a ∙ s) x) (act s x ≟ x)))
      where
      to : act a x ≡ act (a ∙ s) x → act s x ≡ x
      to h = P.trans (P.sym (act-inv a (act s x))) (P.trans (P.cong (act (inv a)) (P.sym (P.trans h (act-∙ a s x)))) (act-inv a x))
      from : act s x ≡ x → act a x ≡ act (a ∙ s) x
      from h = P.sym (P.trans (act-∙ a s x) (P.cong (act a) h))


  stabilizer-sum : dot W W ≈ sum {g} (λ (a : Fin g) → sum {g} (λ s → [ act s x ≟? x ] * K s))
  stabilizer-sum = inner-sum-sum w w (λ s → [ act s x ≟? x ] * K s) pairs
    where
    w : Fin g → Fin (X Data.Nat.Base.* p) → Carrier
    w a = tensor (e (act a x)) (u a)
    does-sym : ∀ y z → does (y ≟ z) ≡ does (z ≟ y)
    does-sym y z = does-⇔ P.sym P.sym (y ≟ z) (z ≟ y)
    pairs : ∀ a b → dot (w a) (w b) ≈ [ act (inv a ∙ b) x ≟? x ] * K (inv a ∙ b)
    pairs a b = trans (tensor-dot (e (act a x)) (e (act b x)) (u a) (u b)) (*-cong
      (trans (one-hot (act a x) (act b x)) (trans (reflexive (P.cong (λ t → if t then 1# else 0#) (P.trans (does-sym (act b x) (act a x)) (P.cong (λ c → does (act a x ≟ act c x)) (P.sym (cancelʳ a b))))))
        (cancel a (inv a ∙ b))))
      (gram a b))
