{-# OPTIONS --safe --without-K #-}
-- Ruzsa's triangle inequality for finite sets in a finite abelian group:
--   |A − C|·|B| ≤ |A − B|·|B − C|.
-- Proof (Ruzsa's argument): for each
-- s ∈ A − C fix a representation s = a_s − c_s, found by finite search
-- (`representative`). The map (s, b) ↦ (a_s − b, b − c_s) sends
-- (A − C) × B into (A − B) × (B − C) and is injective: the sum of the two
-- components is s, which determines a_s, and then b = a_s − (a_s − b).
-- `Counting.ProductInjection` turns the injection into the inequality.
-- Related formalization: Mathlib `Finset.ruzsa_triangle_inequality_sub_sub_sub`
-- (Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean), stated with C − B,
-- which has the size of B − C. This file gives a direct proof with explicit
-- representatives.
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Counting.RuzsaTriangle {n : ℕ} (G : Group n) where

open import Data.Nat.Base as ℕ using (zero; suc; _*_; _+_; _≤_)
open import Data.Nat.Properties using (≤-trans)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties as FinP using (any?; combine-injective; remQuot-combine; combine-remQuot)
open import Data.Bool.Base using (Bool; true; false; _∧_)
import Data.Bool.Properties as BoolP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂; uncurry)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Counting.FreeOrbits using ([_])
open import Counting.ProductInjection as PI using (size; pairs; size-pairs; product-injection)
open import Algebra.Bundles using () renaming (Group to GroupBundle)
import Algebra.Properties.Group as GP

open Group G using (_∙_; e; neg; laws; assoc; inverseʳ; inverseˡ; identityʳ; identityˡ)

private
  bundle : GroupBundle _ _
  bundle = record { isGroup = Algebra.Structures.IsAbelianGroup.isGroup laws }
    where import Algebra.Structures
  open GP bundle using (⁻¹-anti-homo-∙)

Subset : Set
Subset = PI.Subset n

infixl 6 _-_
_-_ : Fin n → Fin n → Fin n
x - y = x ∙ neg y

-- s = a − c with a ∈ A, c ∈ C.
Represents : Subset → Subset → Fin n → Fin n × Fin n → Set
Represents A C s (a , c) = A a ≡ true × C c ≡ true × a - c ≡ s

represents? : ∀ A C s p → Dec (Represents A C s p)
represents? A C s (a , c) = (A a BoolP.≟ true) ×? ((C c BoolP.≟ true) ×? (a - c FinP.≟ s))

Rep : Subset → Subset → Fin n → Set
Rep A C s = ∃ λ a → ∃ λ c → Represents A C s (a , c)

rep? : ∀ A C s → Dec (Rep A C s)
rep? A C s = any? (λ a → any? (λ c → represents? A C s (a , c)))

-- The difference set A − C.
difference : Subset → Subset → Subset
difference A C s = does (rep? A C s)

private
  pick : ∀ {A C s} → Dec (Rep A C s) → Fin n × Fin n
  pick (yes (a , c , _)) = a , c
  pick (no _) = e , e

  pick-spec : ∀ {A C s} (d : Dec (Rep A C s)) → does d ≡ true → Represents A C s (pick d)
  pick-spec (yes (a , c , r)) _ = r

  member : ∀ {A C s} (d : Dec (Rep A C s)) → Rep A C s → does d ≡ true
  member (yes _) _ = refl
  member (no ¬r) r with () ← ¬r r

-- A chosen representation of each s ∈ A − C.
representative : Subset → Subset → Fin n → Fin n × Fin n
representative A C s = pick (rep? A C s)

private
  -- (a − b) ∙ (b − c) = a − c
  telescope : ∀ a b c → (a - b) ∙ (b - c) ≡ a - c
  telescope a b c = trans (assoc a (neg b) (b - c)) (cong (a ∙_) (trans (sym (assoc (neg b) b (neg c)))
    (trans (cong (_∙ neg c) (inverseˡ b)) (identityˡ (neg c)))))

  -- b = neg (a − b) ∙ a
  recover : ∀ a b → b ≡ neg (a - b) ∙ a
  recover a b = sym (trans (cong (_∙ a) (⁻¹-anti-homo-∙ a (neg b)))
    (trans (assoc (neg (neg b)) (neg a) a) (trans (cong (neg (neg b) ∙_) (inverseˡ a))
    (trans (identityʳ (neg (neg b))) (GP.⁻¹-involutive bundle b)))))

ruzsa-triangle : ∀ A B C → size (difference A C) * size B ≤ size (difference A B) * size (difference B C)
ruzsa-triangle A B C = ≤-trans
  (product-injection (difference A C) B (pairs (difference A B) (difference B C)) h into injective)
  (ℕP.≤-reflexive (size-pairs (difference A B) (difference B C)))
  where
  a_ c_ : Fin n → Fin n
  a_ s = proj₁ (representative A C s)
  c_ s = proj₂ (representative A C s)

  h : Fin n → Fin n → Fin (n * n)
  h s b = combine (a_ s - b) (b - c_ s)

  spec : ∀ s → difference A C s ≡ true → Represents A C s (representative A C s)
  spec s = pick-spec (rep? A C s)

  into : ∀ s b → difference A C s ≡ true → B b ≡ true → pairs (difference A B) (difference B C) (h s b) ≡ true
  into s b inAC inB = let aA , cC , _ = spec s inAC in
    subst (λ r → difference A B (proj₁ r) ∧ difference B C (proj₂ r) ≡ true)
      (sym (remQuot-combine (a_ s - b) (b - c_ s)))
      (cong₂ _∧_ (member (rep? A B (a_ s - b)) (a_ s , b , aA , inB , refl))
                 (member (rep? B C (b - c_ s)) (b , c_ s , inB , cC , refl)))

  injective : ∀ s b s′ b′ → difference A C s ≡ true → B b ≡ true → difference A C s′ ≡ true → B b′ ≡ true →
    h s b ≡ h s′ b′ → s ≡ s′ × b ≡ b′
  injective s b s′ b′ p _ p′ _ eq = s≡ , b≡
    where
    parts = combine-injective (a_ s - b) (b - c_ s) (a_ s′ - b′) (b′ - c_ s′) eq
    s≡ : s ≡ s′
    s≡ = trans (sym (proj₂ (proj₂ (spec s p))))
           (trans (trans (sym (telescope (a_ s) b (c_ s))) (trans (cong₂ _∙_ (proj₁ parts) (proj₂ parts)) (telescope (a_ s′) b′ (c_ s′))))
           (proj₂ (proj₂ (spec s′ p′))))
    b≡ : b ≡ b′
    b≡ = trans (recover (a_ s) b) (trans (cong₂ (λ u a → neg u ∙ a) (proj₁ parts) (cong a_ s≡)) (sym (recover (a_ s′) b′)))
