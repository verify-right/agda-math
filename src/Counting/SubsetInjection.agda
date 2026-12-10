{-# OPTIONS --safe --without-K #-}
-- Counting through an injection between subsets.
--
-- If h : Fin n → Fin m maps the subset P into the subset Q and is
-- injective on P, then |P| ≤ |Q| (`subset-injection`). Proof:
--   |P| = Σ_x [P x]·Σ_y [h x = y] = Σ_y Σ_x [P x ∧ h x = y],
-- and each inner sum is at most [Q y], since at most one x ∈ P hits y
-- (`at-most-one`).
module Counting.SubsetInjection where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-identityʳ; module ≤-Reasoning)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Counting.FreeOrbits using ([_])
import Data.Nat.Properties
import Data.Fin.Properties

private
  Σ-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  Σ-mono {zero} _ = z≤n
  Σ-mono {suc n} h = +-mono-≤ (h F.zero) (Σ-mono (λ i → h (F.suc i)))

  zeros : ∀ {n} (f : Fin n → Bool) → (∀ i → f i ≡ false) → sum (λ i → [ f i ]) ≡ 0
  zeros {zero} f z = refl
  zeros {suc n} f z rewrite z F.zero = zeros {n} (λ i → f (F.suc i)) (λ i → z (F.suc i))

  -- Σ_y [x = y] = 1.
  point : ∀ {m} (x : Fin m) → sum (λ y → [ does (x ≟ y) ]) ≡ 1
  point {suc m} F.zero = cong suc (zeros {m} (λ y → does (F.zero ≟ F.suc y)) (λ _ → refl))
  point {suc m} (F.suc x) = trans (cong (λ s → s) (sum-cong-≋ {m} (λ y → cong [_] (suc-eq x y)))) (point x)
    where
    suc-eq : ∀ {m} (a b : Fin m) → does (F.suc a ≟ F.suc b) ≡ does (a ≟ b)
    suc-eq a b with a ≟ b
    ... | yes _ = refl
    ... | no _ = refl

-- If any two true positions coincide, at most one position is true.
at-most-one : ∀ {n} (f : Fin n → Bool) → (∀ i j → f i ≡ true → f j ≡ true → i ≡ j) → sum (λ i → [ f i ]) ≤ 1
at-most-one {zero} f u = z≤n
at-most-one {suc n} f u with f F.zero in e
... | true = ≤-reflexive (cong suc (zeros {n} (λ i → f (F.suc i)) rest))
  where
  rest : ∀ i → f (F.suc i) ≡ false
  rest i with f (F.suc i) in e′
  ... | true = case (u F.zero (F.suc i) e e′)
    where case : F.zero ≡ F.suc i → _
          case ()
  ... | false = refl
... | false = at-most-one (λ i → f (F.suc i)) (λ i j p q → Data.Fin.Properties.suc-injective (u (F.suc i) (F.suc j) p q))

-- At most [Q y] of the x ∈ P hit y.
private
  hits : ∀ {n m} (P : Fin n → Bool) (Q : Fin m → Bool) (h : Fin n → Fin m) →
    (∀ x → P x ≡ true → Q (h x) ≡ true) → (∀ x x′ → P x ≡ true → P x′ ≡ true → h x ≡ h x′ → x ≡ x′) →
    ∀ y → sum (λ x → [ P x ∧ does (h x ≟ y) ]) ≤ [ Q y ]
  hits P Q h into inj y with Q y in eQ
  ... | true = at-most-one (λ x → P x ∧ does (h x ≟ y)) unique
    where
    unique : ∀ i j → (P i ∧ does (h i ≟ y)) ≡ true → (P j ∧ does (h j ≟ y)) ≡ true → i ≡ j
    unique i j p q with P i in ei | h i ≟ y | P j in ej | h j ≟ y
    ... | true | yes a | true | yes b = inj i j ei ej (trans a (sym b))
  ... | false = ≤-reflexive (zeros _ none)
    where
    none : ∀ x → (P x ∧ does (h x ≟ y)) ≡ false
    none x with P x in ep | h x ≟ y
    ... | false | _ = refl
    ... | true | no _ = refl
    ... | true | yes refl with () ← trans (sym eQ) (into x ep)

  split : ∀ (b : Bool) {m} (g : Fin m → Bool) → [ b ] * sum (λ y → [ g y ]) ≡ sum (λ y → [ b ∧ g y ])
  split false {m} g = sym (zeros {m} (λ _ → false) (λ _ → refl))
  split true g = Data.Nat.Properties.+-identityʳ _

subset-injection : ∀ {n m} (P : Fin n → Bool) (Q : Fin m → Bool) (h : Fin n → Fin m) →
  (∀ x → P x ≡ true → Q (h x) ≡ true) → (∀ x x′ → P x ≡ true → P x′ ≡ true → h x ≡ h x′ → x ≡ x′) →
  sum (λ x → [ P x ]) ≤ sum (λ y → [ Q y ])
subset-injection {n} {m} P Q h into inj = begin
  sum (λ x → [ P x ])                                     ≡⟨ sum-cong-≋ {n} (λ x → trans (sym (*-identityʳ _)) (trans (cong ([ P x ] *_) (sym (point (h x)))) (split (P x) (λ y → does (h x ≟ y))))) ⟩
  sum (λ x → sum (λ y → [ P x ∧ does (h x ≟ y) ]))        ≡⟨ ∑-comm {n} {m} (λ x y → [ P x ∧ does (h x ≟ y) ]) ⟩
  sum (λ y → sum (λ x → [ P x ∧ does (h x ≟ y) ]))        ≤⟨ Σ-mono (hits P Q h into inj) ⟩
  sum (λ y → [ Q y ]) ∎
  where open ≤-Reasoning
