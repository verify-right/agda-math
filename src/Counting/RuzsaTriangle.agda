{-# OPTIONS --safe --without-K #-}
-- Ruzsa's triangle inequality for finite sets in a finite abelian group:
--   |A − C|·|B| ≤ |A − B|·|B − C|.
-- Proof (Ruzsa's argument): for each
-- s ∈ A − C fix a representation s = a_s − c_s, found by finite search
-- (`representative`). The map (s, b) ↦ (a_s − b, b − c_s) sends
-- (A − C) × B into (A − B) × (B − C) and is injective: the sum of the two
-- components is s, which determines a_s, and then b = a_s − (a_s − b).
-- Pairs are encoded in Fin (n·n) by `combine`; `Counting.SubsetInjection`
-- turns the injection into the inequality.
-- Related formalization: Mathlib `Finset.ruzsa_triangle_inequality_sub_sub_sub`
-- (Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean), stated with C − B,
-- which has the size of B − C. This file gives a direct proof with explicit
-- representatives.
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Counting.RuzsaTriangle {n : ℕ} (G : Group n) where

open import Data.Nat.Base as ℕ using (zero; suc; _*_; _+_; _≤_)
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
open import Counting.SubsetInjection using (subset-injection)
open import Counting.Finite using (sum-combine)
open import Algebra.Bundles using () renaming (Group to GroupBundle)
import Algebra.Properties.Group as GP

open Group G using (_∙_; e; neg; laws; assoc; inverseʳ; inverseˡ; identityʳ; identityˡ)

private
  bundle : GroupBundle _ _
  bundle = record { isGroup = Algebra.Structures.IsAbelianGroup.isGroup laws }
    where import Algebra.Structures
  open GP bundle using (⁻¹-anti-homo-∙)

Subset : Set
Subset = Fin n → Bool

size : Subset → ℕ
size P = sum (λ x → [ P x ])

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

  [∧] : ∀ x y → [ x ∧ y ] ≡ [ x ] * [ y ]
  [∧] false y = refl
  [∧] true y = sym (ℕP.+-identityʳ [ y ])

  sum-scaleˡ : ∀ {m} c (f : Fin m → ℕ) → sum (λ j → c * f j) ≡ c * sum f
  sum-scaleˡ {zero} c f = sym (ℕP.*-zeroʳ c)
  sum-scaleˡ {suc m} c f = trans (cong (c * f Fin.zero +_) (sum-scaleˡ c (λ j → f (Fin.suc j))))
    (sym (ℕP.*-distribˡ-+ c (f Fin.zero) (sum (λ j → f (Fin.suc j)))))
    where import Data.Fin.Base as Fin

  sum-scaleʳ : ∀ {m} (f : Fin m → ℕ) c → sum (λ j → f j * c) ≡ sum f * c
  sum-scaleʳ {zero} f c = refl
  sum-scaleʳ {suc m} f c = trans (cong (f Fin.zero * c +_) (sum-scaleʳ (λ j → f (Fin.suc j)) c))
    (sym (ℕP.*-distribʳ-+ c (f Fin.zero) (sum (λ j → f (Fin.suc j)))))
    where import Data.Fin.Base as Fin

  -- Pairs as a subset of Fin (n·n).
  pairs : Subset → Subset → Fin (n * n) → Bool
  pairs P Q k = P (proj₁ (remQuot {n} n k)) ∧ Q (proj₂ (remQuot {n} n k))

  size-pairs : ∀ P Q → sum (λ k → [ pairs P Q k ]) ≡ size P * size Q
  size-pairs P Q = trans (sum-combine n n _) (trans
    (sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {n} (λ j → trans (cong (λ r → [ P (proj₁ r) ∧ Q (proj₂ r) ]) (remQuot-combine i j)) ([∧] (P i) (Q j))))
      (sum-scaleˡ [ P i ] (λ j → [ Q j ]))))
    (sum-scaleʳ (λ i → [ P i ]) (size Q)))

ruzsa-triangle : ∀ A B C → size (difference A C) * size B ≤ size (difference A B) * size (difference B C)
ruzsa-triangle A B C = subst₂ _≤_ (size-pairs (difference A C) B) (size-pairs (difference A B) (difference B C))
  (subset-injection (pairs (difference A C) B) (pairs (difference A B) (difference B C)) h into injective)
  where
  a_ c_ : Fin n → Fin n
  a_ s = proj₁ (representative A C s)
  c_ s = proj₂ (representative A C s)

  image : Fin n → Fin n → Fin (n * n)
  image s b = combine (a_ s - b) (b - c_ s)

  h : Fin (n * n) → Fin (n * n)
  h k = image (proj₁ (remQuot {n} n k)) (proj₂ (remQuot {n} n k))

  spec : ∀ s → difference A C s ≡ true → Represents A C s (representative A C s)
  spec s = pick-spec (rep? A C s)

  ∧-split : ∀ {x y} → x ∧ y ≡ true → x ≡ true × y ≡ true
  ∧-split {true} {true} _ = refl , refl

  into : ∀ k → pairs (difference A C) B k ≡ true → pairs (difference A B) (difference B C) (h k) ≡ true
  into k p with ∧-split {difference A C _} p
  ... | inAC , inB = let s = proj₁ (remQuot {n} n k); b = proj₂ (remQuot {n} n k)
                         aA , cC , _ = spec s inAC in
    subst (λ r → difference A B (proj₁ r) ∧ difference B C (proj₂ r) ≡ true)
      (sym (remQuot-combine (a_ s - b) (b - c_ s)))
      (cong₂ _∧_ (member (rep? A B (a_ s - b)) (a_ s , b , aA , inB , refl))
                 (member (rep? B C (b - c_ s)) (b , c_ s , inB , cC , refl)))

  injective : ∀ k k′ → pairs (difference A C) B k ≡ true → pairs (difference A C) B k′ ≡ true → h k ≡ h k′ → k ≡ k′
  injective k k′ p p′ eq = trans (sym (combine-remQuot {n} n k)) (trans (cong (uncurry combine) same) (combine-remQuot {n} n k′))
    where
    s = proj₁ (remQuot {n} n k); b = proj₂ (remQuot {n} n k)
    s′ = proj₁ (remQuot {n} n k′); b′ = proj₂ (remQuot {n} n k′)
    parts = combine-injective (a_ s - b) (b - c_ s) (a_ s′ - b′) (b′ - c_ s′) eq
    sum-eq : a_ s - c_ s ≡ a_ s′ - c_ s′
    sum-eq = trans (sym (telescope (a_ s) b (c_ s))) (trans (cong₂ _∙_ (proj₁ parts) (proj₂ parts)) (telescope (a_ s′) b′ (c_ s′)))
    s≡ : s ≡ s′
    s≡ = trans (sym (proj₂ (proj₂ (spec s (proj₁ (∧-split {difference A C s} p))))))
           (trans sum-eq (proj₂ (proj₂ (spec s′ (proj₁ (∧-split {difference A C s′} p′))))))
    b≡ : b ≡ b′
    b≡ = trans (recover (a_ s) b) (trans (cong₂ (λ u a → neg u ∙ a) (proj₁ parts) (cong a_ s≡)) (sym (recover (a_ s′) b′)))
    same : remQuot n k ≡ remQuot n k′
    same = cong₂ _,_ s≡ b≡
