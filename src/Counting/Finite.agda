{-# OPTIONS --safe --without-K #-}
-- Counting on finite types, invariance under bijections.
--
-- A finite type X comes with an enumeration Fin M ↔ X. The number of x
-- satisfying a decidable property P is Σ_{i<M} [P(eᵢ)] (`count`). A
-- bijection φ : X → X with inverse ψ carries P to Q when P x holds
-- exactly if Q(φ x) does; then P and Q have the same count
-- (`count-bijection`). The proof transports φ to a permutation of Fin M
-- and uses the permutation invariance of finite sums (stdlib
-- `Algebra.Properties.CommutativeMonoid.Sum.sum-permute`).
-- Vectors Vec (Fin N) n are enumerated by Fin (Nⁿ) (`vectors`, from stdlib
-- `Fin[m^n]↔Fin[m]^n` and `↔Vec`, which need no function
-- extensionality).
module Counting.Finite where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (permutation; _⟨$⟩ʳ_)
open import Data.Vec.Base using (Vec)
open import Function.Bundles using (_↔_; Inverse)
open import Function.Properties.Inverse using (↔-trans)
open import Data.Vec.Recursive using (Fin[m^n]↔Fin[m]^n)
open import Data.Vec.Recursive.Properties using (↔Vec)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality
open import Data.Empty using (⊥-elim)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-permute; sum-cong-≋)

record Finite (X : Set) : Set where
  field
    size : ℕ
    enumerate : Fin size ↔ X
  open Inverse enumerate public using (to; from; strictlyInverseˡ; strictlyInverseʳ)
open Finite public

-- [b] as 0 or 1.
indicator : Bool → ℕ
indicator b = if b then 1 else 0

count : ∀ {X} → Finite X → ∀ {p} {P : Pred X p} → Decidable P → ℕ
count E P? = sum (λ i → indicator (does (P? (to E i))))

-- Equivalent decidable propositions have equal truth values.
does-⇔ : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → (B → A) → (x : Dec A) (y : Dec B) → does x ≡ does y
does-⇔ f g (yes _) (yes _) = refl
does-⇔ f g (yes a) (no ¬b) = ⊥-elim (¬b (f a))
does-⇔ f g (no ¬a) (yes b) = ⊥-elim (¬a (g b))
does-⇔ f g (no _) (no _) = refl

count-bijection : ∀ {X} (E : Finite X) {p q} {P : Pred X p} {Q : Pred X q} (P? : Decidable P) (Q? : Decidable Q)
  (φ ψ : X → X) → (∀ x → φ (ψ x) ≡ x) → (∀ x → ψ (φ x) ≡ x) →
  (∀ x → does (P? x) ≡ does (Q? (φ x))) → count E P? ≡ count E Q?
count-bijection E P? Q? φ ψ φψ ψφ P⇔Q = begin
  sum (λ i → indicator (does (P? (to E i))))
    ≡⟨ sum-cong-≋ (λ i → trans (cong indicator (P⇔Q (to E i))) (cong (λ x → indicator (does (Q? x))) (sym (strictlyInverseˡ E _)))) ⟩
  sum (λ i → g (π ⟨$⟩ʳ i))
    ≡⟨ sum-permute g π ⟨
  sum g ∎
  where
  open ≡-Reasoning
  g = λ j → indicator (does (Q? (to E j)))
  π = permutation (λ i → from E (φ (to E i))) (λ j → from E (ψ (to E j)))
    (λ j → trans (cong (λ x → from E (φ x)) (strictlyInverseˡ E _)) (trans (cong (from E) (φψ (to E j))) (strictlyInverseʳ E j)))
    (λ i → trans (cong (λ x → from E (ψ x)) (strictlyInverseˡ E _)) (trans (cong (from E) (ψφ (to E i))) (strictlyInverseʳ E i)))

-- Vec (Fin N) n has Nⁿ elements.
vectors : ∀ N n → Finite (Vec (Fin N) n)
vectors N n = record { size = N ^ n ; enumerate = ↔-trans (Fin[m^n]↔Fin[m]^n N n) (↔Vec n) }
