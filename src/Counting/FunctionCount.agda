{-# OPTIONS --safe --without-K #-}
-- Counting finite functions without function extensionality.
--
-- Functions Fin n → Fin N are counted through their tables:
--   countF P? = #{v ∈ Vec (Fin N) n : P(lookup v)}                (`countF`).
-- For a predicate respecting pointwise equality ≗ this is the count of
-- functions: every f has the table tabulate f with lookup (tabulate f) ≗ f
-- (`table`). Counts are invariant under maps φ, ψ on functions that respect
-- ≗ and are mutually inverse up to ≗ (`countF-bijection`): conjugating by
-- tabulate/lookup gives honest inverse bijections of tables, since tables
-- of pointwise-equal functions are equal (`tabulate-cong`), and then
-- `Counting.Finite.count-bijection` applies. There are Nⁿ functions (`countF-all`).
module Counting.FunctionCount where

open import Data.Nat.Base using (ℕ; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Unary using (Pred; Decidable)
open import Counting.Finite using (count; count-bijection; vectors; does-⇔)

Fun : ℕ → ℕ → Set
Fun n N = Fin n → Fin N

Respects≗ : ∀ {n N p} → Pred (Fun n N) p → Set p
Respects≗ P = ∀ {f g} → f ≗ g → P f → P g

countF : ∀ {n N p} {P : Pred (Fun n N) p} → Decidable P → ℕ
countF {n} {N} P? = count (vectors N n) (λ v → P? (lookup v))

table : ∀ {n N} (f : Fun n N) → lookup (tabulate f) ≗ f
table f i = lookup∘tabulate f i

module _ {n N : ℕ} where

  -- φ, ψ inverse up to ≗ and respecting ≗.
  countF-bijection : ∀ {p q} {P : Pred (Fun n N) p} {Q : Pred (Fun n N) q} (P? : Decidable P) (Q? : Decidable Q)
    (φ ψ : Fun n N → Fun n N) →
    (∀ {f g} → f ≗ g → φ f ≗ φ g) → (∀ {f g} → f ≗ g → ψ f ≗ ψ g) →
    (∀ f → φ (ψ f) ≗ f) → (∀ f → ψ (φ f) ≗ f) →
    Respects≗ Q →
    (∀ f → P f → Q (φ f)) → (∀ f → Q (φ f) → P f) →
    countF P? ≡ countF Q?
  countF-bijection P? Q? φ ψ φ-cong ψ-cong φψ ψφ Q-resp to fro =
    count-bijection (vectors N n) (λ v → P? (lookup v)) (λ v → Q? (lookup v)) Φ Ψ ΦΨ ΨΦ same
    where
    Φ Ψ : Vec (Fin N) n → Vec (Fin N) n
    Φ v = tabulate (φ (lookup v))
    Ψ v = tabulate (ψ (lookup v))
    ΦΨ : ∀ v → Φ (Ψ v) ≡ v
    ΦΨ v = trans (tabulate-cong (λ i → trans (φ-cong (table (ψ (lookup v))) i) (φψ (lookup v) i))) (tabulate∘lookup v)
    ΨΦ : ∀ v → Ψ (Φ v) ≡ v
    ΨΦ v = trans (tabulate-cong (λ i → trans (ψ-cong (table (φ (lookup v))) i) (ψφ (lookup v) i))) (tabulate∘lookup v)
    same : ∀ v → does (P? (lookup v)) ≡ does (Q? (lookup (Φ v)))
    same v = does-⇔ (λ p → Q-resp (λ i → sym (table (φ (lookup v)) i)) (to (lookup v) p))
                    (λ q → fro (lookup v) (Q-resp (table (φ (lookup v))) q))
                    (P? (lookup v)) (Q? (lookup (Φ v)))

-- There are Nⁿ functions Fin n → Fin N (`countF-all`).
private
  open import Data.Nat.Base using (zero; suc; _*_)
  open import Data.Unit.Base using (⊤; tt)
  open import Counting.Finite using (Finite; size)
  open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum)

  vectors-size : ∀ N n → size (vectors N n) ≡ N ^ n
  vectors-size N zero = refl
  vectors-size N (suc n) = cong (N *_) (vectors-size N n)

  ones : ∀ m → sum {m} (λ _ → 1) ≡ m
  ones zero = refl
  ones (suc m) = cong suc (ones m)

countF-all : ∀ n N → countF {n} {N} {P = λ _ → ⊤} (λ _ → yes tt) ≡ N ^ n
countF-all n N = trans (ones (size (vectors N n))) (vectors-size N n)
