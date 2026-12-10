{-# OPTIONS --safe --without-K #-}
-- Weighted sums over enumerated finite types, in a commutative monoid.
--
-- For a finite type X (`Counting.Finite.Finite`: an enumeration
-- Fin M ↔ X), Σ[ E ] F = Σ_{i<M} F(eᵢ).
--   * `enumeration-independent`: two enumerations of X give the same sum
--     (they differ by a permutation of indices; stdlib `sum-permute`).
--   * `bijection`: for a bijection φ : X ↔ Y, Σ_Y F = Σ_X F ∘ φ (sum over
--     the enumeration of Y transported along φ, `transport`).
--   * `vectorsᴱ E n`: Vec X n is finite, enumerated head first;
--     `cons-sum`: Σ_{Vec X (n+1)} G = Σ_{x} Σ_{Vec X n} G(x ∷ w).
--   * `sum-combine`: Σ_{k < m·n} f k = Σ_{i<m} Σ_{j<n} f(combine i j).
-- Generalizes `Counting.Finite.count-bijection` and `count-cons` from
-- counts in ℕ to sums in any commutative monoid.
open import Algebra.Bundles using (CommutativeMonoid)
module Counting.WeightedFinite {c ℓ} (M : CommutativeMonoid c ℓ) where

open CommutativeMonoid M renaming (Carrier to C)
open import Algebra.Properties.CommutativeMonoid.Sum M using (sum; sum-permute; sum-cong-≋)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base as F using (Fin; _↑ˡ_; _↑ʳ_; combine; remQuot)
open import Data.Fin.Properties using (*↔×; remQuot-combine)
open import Data.Fin.Permutation using (permutation; _⟨$⟩ʳ_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Counting.Finite using (Finite; size; enumerate; to; from; strictlyInverseˡ; strictlyInverseʳ)

Σ[_] : ∀ {X} → Finite X → (X → C) → C
Σ[ E ] F = sum {size E} (λ i → F (to E i))

Σ-cong : ∀ {X} (E : Finite X) {F G : X → C} → (∀ x → F x ≈ G x) → Σ[ E ] F ≈ Σ[ E ] G
Σ-cong E e = sum-cong-≋ {size E} (λ i → e (to E i))

-- Two enumerations of the same type give the same sum.
enumeration-independent : ∀ {X} (E E′ : Finite X) (F : X → C) → Σ[ E ] F ≈ Σ[ E′ ] F
enumeration-independent E E′ F = trans (sum-permute (λ i → F (to E i)) π)
  (sum-cong-≋ {size E′} (λ j → reflexive (P.cong F (strictlyInverseˡ E (to E′ j)))))
  where
  π = permutation (λ j → from E (to E′ j)) (λ i → from E′ (to E i))
    (λ i → P.trans (P.cong (from E) (strictlyInverseˡ E′ (to E i))) (strictlyInverseʳ E i))
    (λ j → P.trans (P.cong (from E′) (strictlyInverseˡ E (to E′ j))) (strictlyInverseʳ E′ j))

-- Transport an enumeration along a bijection.
transport : ∀ {X Y} → Finite X → X ↔ Y → Finite Y
transport E φ = record { size = size E ; enumerate = ↔-trans (enumerate E) φ }

-- Sums are invariant under bijections: Σ_Y F = Σ_X F ∘ φ.
bijection : ∀ {X Y} (E : Finite X) (E′ : Finite Y) (φ : X ↔ Y) (F : Y → C) →
  Σ[ E′ ] F ≈ Σ[ E ] (λ x → F (Inverse.to φ x))
bijection E E′ φ F = enumeration-independent E′ (transport E φ) F

------------------------------------------------------------------------
-- Index arithmetic.

sum-↑ : ∀ a b (f : Fin (a + b) → C) → sum {a + b} f ≈ sum {a} (λ i → f (i ↑ˡ b)) ∙ sum {b} (λ j → f (a ↑ʳ j))
sum-↑ zero b f = sym (identityˡ _)
sum-↑ (suc a) b f = trans (∙-congˡ (sum-↑ a b (λ k → f (F.suc k)))) (sym (assoc (f F.zero) _ _))

sum-combine : ∀ m n (f : Fin (m * n) → C) → sum {m * n} f ≈ sum {m} (λ i → sum {n} (λ j → f (combine i j)))
sum-combine zero n f = refl
sum-combine (suc m) n f = trans (sum-↑ n (m * n) f) (∙-congˡ (sum-combine m n (λ k → f (n ↑ʳ k))))

------------------------------------------------------------------------
-- Vectors over a finite alphabet.

vectorsᴱ : ∀ {X} → Finite X → ∀ n → Finite (Vec X n)
vectorsᴱ E zero = record { size = 1 ; enumerate = mk↔ₛ′ (λ _ → []) (λ _ → F.zero) (λ { [] → P.refl }) (λ { F.zero → P.refl ; (F.suc ()) }) }
vectorsᴱ {X} E (suc n) = record { size = size E * size V ; enumerate = ↔-trans *↔× (mk↔ₛ′ cons uncons cons-uncons uncons-cons) }
  where
  V = vectorsᴱ E n
  cons : Fin (size E) × Fin (size V) → Vec X (suc n)
  cons (i , k) = to E i ∷ to V k
  uncons : Vec X (suc n) → Fin (size E) × Fin (size V)
  uncons (x ∷ w) = from E x , from V w
  cons-uncons : ∀ v → cons (uncons v) ≡ v
  cons-uncons (x ∷ w) = P.cong₂ _∷_ (strictlyInverseˡ E x) (strictlyInverseˡ V w)
  uncons-cons : ∀ p → uncons (cons p) ≡ p
  uncons-cons (i , k) = P.cong₂ _,_ (strictlyInverseʳ E i) (strictlyInverseʳ V k)

-- Head-first recursion for sums over vectors.
cons-sum : ∀ {X} (E : Finite X) n (G : Vec X (suc n) → C) →
  Σ[ vectorsᴱ E (suc n) ] G ≈ Σ[ E ] (λ x → Σ[ vectorsᴱ E n ] (λ w → G (x ∷ w)))
cons-sum E n G = trans (sum-combine (size E) (size V) (λ k → g (remQuot (size V) k)))
  (sum-cong-≋ {size E} (λ i → sum-cong-≋ {size V} (λ k → reflexive (P.cong g (remQuot-combine i k)))))
  where
  V = vectorsᴱ E n
  g : Fin (size E) × Fin (size V) → C
  g (i , k) = G (to E i ∷ to V k)
