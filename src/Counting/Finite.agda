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
-- Vectors Vec (Fin N) n are enumerated by Fin (Nⁿ) (`vectors`): Fin (N·Nⁿ)
-- is Fin N × Fin Nⁿ by `combine`/`remQuot`, then head and tail. A count
-- over vectors of length n + 1 is a sum over the head of counts over the
-- tail (`count-cons`).
module Counting.Finite where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (permutation; _⟨$⟩ʳ_)
open import Data.Vec.Base using (Vec)
open import Function.Bundles using (_↔_; Inverse)
open import Function.Properties.Inverse using (↔-trans)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Nat.Base using (zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-assoc)
import Data.Fin.Base as F
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; combine)
open import Data.Fin.Properties using (*↔×; remQuot-combine)
open import Data.Product.Base using (_,_; _×_)
open import Function.Bundles using (mk↔ₛ′)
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
vectors N zero = record { size = 1 ; enumerate = mk↔ₛ′ (λ _ → []) (λ _ → F.zero) (λ { [] → refl }) (λ { F.zero → refl ; (F.suc ()) }) }
vectors N (suc n) = record { size = N * size V ; enumerate = ↔-trans *↔× (mk↔ₛ′ cons uncons cons-uncons uncons-cons) }
  where
  V = vectors N n
  cons : Fin N × Fin (size V) → Vec (Fin N) (suc n)
  cons (x , i) = x ∷ to V i
  uncons : Vec (Fin N) (suc n) → Fin N × Fin (size V)
  uncons (x ∷ w) = x , from V w
  cons-uncons : ∀ v → cons (uncons v) ≡ v
  cons-uncons (x ∷ w) = cong (x ∷_) (strictlyInverseˡ V w)
  uncons-cons : ∀ p → uncons (cons p) ≡ p
  uncons-cons (x , i) = cong (x ,_) (strictlyInverseʳ V i)

private
  -- Σ_{k < a+b} f k = Σ_{i<a} f(i ↑ˡ b) + Σ_{j<b} f(a ↑ʳ j).
  sum-↑ : ∀ a b (f : Fin (a + b) → ℕ) → sum {a + b} f ≡ sum {a} (λ i → f (i ↑ˡ b)) + sum {b} (λ j → f (a ↑ʳ j))
  sum-↑ zero b f = refl
  sum-↑ (suc a) b f = trans (cong (f F.zero +_) (sum-↑ a b (λ k → f (F.suc k)))) (sym (+-assoc (f F.zero) _ _))

  -- Σ_{k < m·n} f k = Σ_{i<m} Σ_{j<n} f(combine i j).
  sum-combine : ∀ m n (f : Fin (m * n) → ℕ) → sum {m * n} f ≡ sum {m} (λ i → sum {n} (λ j → f (combine i j)))
  sum-combine zero n f = refl
  sum-combine (suc m) n f = trans (sum-↑ n (m * n) f) (cong (sum {n} (λ j → f (j ↑ˡ m * n)) +_) (sum-combine m n (λ k → f (n ↑ʳ k))))

count-cons : ∀ N n {p} {P : Pred (Vec (Fin N) (suc n)) p} (P? : Decidable P) →
  count (vectors N (suc n)) P? ≡ sum {N} (λ x → count (vectors N n) (λ w → P? (x ∷ w)))
count-cons N n P? = trans step (ext {N} (λ x → ext {size V} (λ i → cong g (remQuot-combine x i))))
  where
  ext : ∀ {m} {f h : Fin m → ℕ} → (∀ i → f i ≡ h i) → sum f ≡ sum h
  ext {f = f} {h} e = sum-cong-≋ {x = f} {y = h} e
  V = vectors N n
  g : Fin N × Fin (size V) → ℕ
  g (y , k) = indicator (does (P? (y ∷ to V k)))
  step : count (vectors N (suc n)) P? ≡ sum {N} (λ x → sum {size V} (λ i → g (F.remQuot (size V) (combine x i))))
  step = sum-combine N (size V) (λ k → g (F.remQuot (size V) k))

