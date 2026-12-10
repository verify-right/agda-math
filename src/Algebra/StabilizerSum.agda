{-# OPTIONS --safe --without-K #-}
-- Squared norm of an orbit-indexed tensor sum.
--
-- Let a finite group G (elements Fin g) act on Fin X, fix x ∈ Fin X and
-- vectors u_a ∈ Rᵖ (a ∈ G) whose Gram matrix depends only on a⁻¹b:
-- ⟨u_a, u_b⟩ = K(a⁻¹b). With one-hot vectors e_y,
--
--   ‖Σ_a e_{a·x} ⊗ u_a‖² = Σ_{a ∈ G} Σ_{s·x = x} K(s)  (= |G|·Σ_{s ∈ Stab x} K(s))
--                                                        (`stabilizer-sum`).
-- Proof: expand bilinearly; ⟨e_y ⊗ u, e_z ⊗ u′⟩ = [y = z]⟨u, u′⟩
-- (`Algebra.GramProduct.tensor-dot`); substitute b = a·s (a bijection of
-- G for fixed a) and cancel a in a·x = a·(s·x). Only the group laws used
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

module _ {p : ℕ} (u : Fin g → Fin p → Carrier) (K : Fin g → Carrier)
  (gram : ∀ a b → dot (u a) (u b) ≈ K (inv a ∙ b)) (x : Fin X) where

  W : Fin (X Data.Nat.Base.* p) → Carrier
  W i = sum (λ a → tensor (e (act a x)) (u a) i)

  private
    Σ-cong : ∀ {n} {f h : Fin n → Carrier} → (∀ i → f i ≈ h i) → sum f ≈ sum h
    Σ-cong {n} {f} {h} eq = CM.sum-cong-≋ {n} {f} {h} eq

    -- dot is additive in each argument.
    dot-sumˡ : ∀ {n m} (w : Fin m → Fin n → Carrier) h → dot (λ i → sum (λ a → w a i)) h ≈ sum (λ a → dot (w a) h)
    dot-sumˡ {n} {m} w h = trans (Σ-cong (λ i → *-distribʳ-sum (h i) (λ a → w a i))) (CM.∑-comm {n} {m} (λ i a → w a i * h i))

    dot-comm : ∀ {n} (f h : Fin n → Carrier) → dot f h ≈ dot h f
    dot-comm f h = Σ-cong (λ i → *-comm (f i) (h i))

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

    -- Σ_b f(b) = Σ_s f(a·s).
    shift : ∀ a (f : Fin g → Carrier) → sum f ≈ sum (λ s → f (a ∙ s))
    shift a f = CM.sum-permute f (permutation (a ∙_) (inv a ∙_) (cancelʳ a) (cancelˡ a))

  stabilizer-sum : dot W W ≈ sum {g} (λ (a : Fin g) → sum {g} (λ s → [ act s x ≟? x ] * K s))
  stabilizer-sum = begin
    dot W W
      ≈⟨ dot-sumˡ (λ a → tensor (e (act a x)) (u a)) W ⟩
    sum {g} (λ a → dot (tensor (e (act a x)) (u a)) W)
      ≈⟨ Σ-cong (λ a → trans (dot-comm (w a) W) (trans (dot-sumˡ w (w a)) (Σ-cong {g} {λ b → dot (w b) (w a)} {λ b → dot (w a) (w b)} (λ b → dot-comm (w b) (w a))))) ⟩
    sum {g} (λ a → sum {g} (λ b → dot (tensor (e (act a x)) (u a)) (tensor (e (act b x)) (u b))))
      ≈⟨ Σ-cong (λ a → Σ-cong (λ b → trans (tensor-dot (e (act a x)) (e (act b x)) (u a) (u b)) (*-cong (one-hot (act a x) (act b x)) (gram a b)))) ⟩
    sum {g} (λ a → sum {g} (λ b → [ act b x ≟? act a x ] * K (inv a ∙ b)))
      ≈⟨ Σ-cong (λ a → shift a (λ b → [ act b x ≟? act a x ] * K (inv a ∙ b))) ⟩
    sum {g} (λ a → sum {g} (λ s → [ act (a ∙ s) x ≟? act a x ] * K (inv a ∙ (a ∙ s))))
      ≈⟨ Σ-cong (λ a → Σ-cong (λ s → *-cong (trans (reflexive (P.cong (λ b → if b then 1# else 0#) (does-sym (act (a ∙ s) x) (act a x)))) (cancel a s)) (reflexive (P.cong K (cancelˡ a s))))) ⟩
    sum {g} (λ a → sum {g} (λ s → [ act s x ≟? x ] * K s)) ∎
    where
    w : Fin g → Fin (X Data.Nat.Base.* p) → Carrier
    w a = tensor (e (act a x)) (u a)
    does-sym : ∀ y z → does (y ≟ z) ≡ does (z ≟ y)
    does-sym y z = does-⇔ P.sym P.sym (y ≟ z) (z ≟ y)
