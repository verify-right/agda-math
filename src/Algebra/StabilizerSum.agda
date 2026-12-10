{-# OPTIONS --safe --without-K #-}
-- Squared norms of orbit-indexed tensor sums reduce to stabilizer sums.
--
-- A finite group G (enumerated as Fin g, product _·_) acts on a finite set
-- X with decidable equality: act (a·s) x = act a (act s x), and each
-- act a is injective. Vectors u_a have Gram matrix ⟨u_a, u_b⟩ = K(a, b)
-- depending only on a⁻¹b: K(a, a·s) = κ(s). For v = Σ_a e_{a·x} ⊗ u_a,
--   ‖v‖² = Σ_{a,b} [a·x = b·x]·K(a, b)                (`norm`, by definition)
--        = |G|·Σ_{s : s·x = x} κ(s)                     (`stabilizer-sum`).
-- Proof: for fixed a substitute b = a·s (s ↦ a·s permutes G, `shift`);
-- a·x = a·(s·x) iff x = s·x by injectivity. Only explicit permutations and
-- finite sums are used; no Hilbert space is constructed.
-- Source: grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/New/Spanning/SecondMoment/PositiveType.lean,
--   `New.norm_sq_sum_tmul_eq_card_mul_sum` (finite constructive counterpart).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Binary.Definitions using (DecidableEquality)
import Algebra.Properties.Semiring.Sum as Sum
module Algebra.StabilizerSum {c ℓ} (R : CommutativeRing c ℓ)
  {g : ℕ} (_·_ : Fin g → Fin g → Fin g)
  (shift : ∀ a (f : Fin g → CommutativeRing.Carrier R) →
     CommutativeRing._≈_ R (Sum.sum (CommutativeRing.semiring R) (λ s → f (a · s))) (Sum.sum (CommutativeRing.semiring R) f))
  {X : Set} (_≟_ : DecidableEquality X) (act : Fin g → X → X)
  (compat : ∀ a s x → act (a · s) x ≡ act a (act s x))
  (injective : ∀ a {y z} → act a y ≡ act a z → y ≡ z) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; if_then_else_)
open import Relation.Nullary using (does; yes; no)
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid setoid

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

module _ (K : Fin g → Fin g → Carrier) (κ : Fin g → Carrier) (invariant : ∀ a s → K a (a · s) ≈ κ s) (x : X) where

  norm : Carrier
  norm = sum (λ a → sum (λ b → [ does (act a x ≟ act b x) ] * K a b))

  -- Σ_{s : s·x = x} κ(s).
  stabilizer : Carrier
  stabilizer = sum (λ s → [ does (x ≟ act s x) ] * κ s)

  private
    same : ∀ a s → does (act a x ≟ act (a · s) x) PE.≡ does (x ≟ act s x)
    same a s with act a x ≟ act (a · s) x | x ≟ act s x
    ... | yes _ | yes _ = PE.refl
    ... | no _ | no _ = PE.refl
    ... | yes e | no ne = Data.Empty.⊥-elim (ne (injective a (PE.trans e (compat a s x))))
      where import Data.Empty
    ... | no ne | yes e = Data.Empty.⊥-elim (ne (PE.trans (PE.cong (act a) e) (PE.sym (compat a s x))))
      where import Data.Empty

    row : ∀ a → sum (λ b → [ does (act a x ≟ act b x) ] * K a b) ≈ stabilizer
    row a = begin
      sum (λ b → [ does (act a x ≟ act b x) ] * K a b)
        ≈⟨ sym (shift a (λ b → [ does (act a x ≟ act b x) ] * K a b)) ⟩
      sum (λ s → [ does (act a x ≟ act (a · s) x) ] * K a (a · s))
        ≈⟨ sum-cong-≋ {g} (λ s → *-cong (reflexive (PE.cong [_] (same a s))) (invariant a s)) ⟩
      stabilizer ∎

  -- ‖v‖² = |G|·stabilizer, with |G| written as a sum of g ones.
  stabilizer-sum : norm ≈ sum (λ (_ : Fin g) → 1#) * stabilizer
  stabilizer-sum = trans (sum-cong-≋ {g} (λ a → trans (row a) (sym (*-identityˡ stabilizer))))
    (sym (Sum.*-distribʳ-sum semiring {g} stabilizer (λ _ → 1#)))
