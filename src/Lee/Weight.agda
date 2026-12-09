{-# OPTIONS --safe --without-K #-}
-- The Lee (ℓ₁) weight and distance on ℤⁿ.
--
-- wt(x) = Σᵢ |xᵢ| and d(x, y) = wt(x − y). Results: the triangle
-- inequality (`weight-+`, `dist-triangle`), symmetry (`dist-comm`),
-- definiteness (`weight≡0⇒zero`), coordinate bound (`coord≤weight`) and
-- invariance under signed permutations of coordinates, the hyperoctahedral
-- group (`weight-signed-permutation`, `dist-signed-permutation`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/IntegerLeeCode.lean,
--   `InformationTheory.intLeeWeight_add_le`, `intLeeDist_comm`,
--   `intLeeDist_triangle`, `natAbs_apply_le_intLeeWeight`,
--   `intLeeWeight_signedPerm`, `intLeeDist_signedPerm` (index type Fin n;
--   a signed permutation is a stdlib `Permutation n n` with a sign vector).
module Lee.Weight where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; ∣_∣; +_; -_)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base as ℕ using (ℕ; _≤_; _+_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Relation.Binary.PropositionalEquality
import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid as Sum
open Sum using (sum; sum-permute; ∑-distrib-+)

Word : ℕ → Set
Word n = Fin n → ℤ

weight : ∀ {n} → Word n → ℕ
weight x = sum (λ i → ∣ x i ∣)

_⊕_ _⊖_ : ∀ {n} → Word n → Word n → Word n
(x ⊕ y) i = x i ℤ.+ y i
(x ⊖ y) i = x i ℤ.- y i

dist : ∀ {n} → Word n → Word n → ℕ
dist x y = weight (x ⊖ y)

sum-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
sum-mono {ℕ.zero} h = ℕ.z≤n
sum-mono {ℕ.suc n} h = ℕP.+-mono-≤ (h zero) (sum-mono (λ i → h (suc i)))

sum-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
sum-cong {ℕ.zero} h = refl
sum-cong {ℕ.suc n} h = cong₂ _+_ (h zero) (sum-cong (λ i → h (suc i)))

weight-+ : ∀ {n} (x y : Word n) → weight (x ⊕ y) ≤ weight x + weight y
weight-+ x y = ℕP.≤-trans (sum-mono (λ i → ℤP.∣i+j∣≤∣i∣+∣j∣ (x i) (y i)))
  (ℕP.≤-reflexive (∑-distrib-+ (λ i → ∣ x i ∣) (λ i → ∣ y i ∣)))

dist-comm : ∀ {n} (x y : Word n) → dist x y ≡ dist y x
dist-comm x y = sum-cong (λ i → ℤP.∣i-j∣≡∣j-i∣ (x i) (y i))

dist-triangle : ∀ {n} (x y z : Word n) → dist x z ≤ dist x y + dist y z
dist-triangle x y z = ℕP.≤-trans (ℕP.≤-reflexive (sum-cong split)) (weight-+ (x ⊖ y) (y ⊖ z))
  where
  split : ∀ i → ∣ x i ℤ.- z i ∣ ≡ ∣ (x i ℤ.- y i) ℤ.+ (y i ℤ.- z i) ∣
  split i = cong ∣_∣ (sym (ℤP.+-minus-telescope (x i) (y i) (z i)))

coord≤weight : ∀ {n} (x : Word n) (i : Fin n) → ∣ x i ∣ ≤ weight x
coord≤weight x zero = ℕP.m≤m+n _ _
coord≤weight x (suc i) = ℕP.≤-trans (coord≤weight (λ j → x (suc j)) i) (ℕP.m≤n+m _ _)

weight≡0⇒zero : ∀ {n} (x : Word n) → weight x ≡ 0 → ∀ i → x i ≡ + 0
weight≡0⇒zero x w i = ℤP.∣i∣≡0⇒i≡0 (ℕP.n≤0⇒n≡0 (ℕP.≤-trans (coord≤weight x i) (ℕP.≤-reflexive w)))

-- A signed permutation: (σ, ε) sends x to i ↦ ±x(σ i).
signed : ∀ {n} → Permutation n n → (Fin n → Bool) → Word n → Word n
signed σ ε x i = if ε i then - x (σ ⟨$⟩ʳ i) else x (σ ⟨$⟩ʳ i)

private
  ∣sign∣ : ∀ b z → ∣ (if b then - z else z) ∣ ≡ ∣ z ∣
  ∣sign∣ true z = ℤP.∣-i∣≡∣i∣ z
  ∣sign∣ false z = refl

weight-signed-permutation : ∀ {n} (σ : Permutation n n) ε (x : Word n) → weight (signed σ ε x) ≡ weight x
weight-signed-permutation σ ε x = begin
  weight (signed σ ε x)              ≡⟨ sum-cong (λ i → ∣sign∣ (ε i) (x (σ ⟨$⟩ʳ i))) ⟩
  sum (λ i → ∣ x (σ ⟨$⟩ʳ i) ∣)      ≡⟨ sym (sum-permute (λ i → ∣ x i ∣) σ) ⟩
  weight x                           ∎
  where open ≡-Reasoning

-- Signed permutations are linear, hence Lee isometries.
signed-⊖ : ∀ {n} (σ : Permutation n n) ε (x y : Word n) i → signed σ ε (x ⊖ y) i ≡ (signed σ ε x ⊖ signed σ ε y) i
signed-⊖ σ ε x y i with ε i
... | true = ℤP.neg-distrib-+ (x (σ ⟨$⟩ʳ i)) (ℤ.- y (σ ⟨$⟩ʳ i))
... | false = refl

dist-signed-permutation : ∀ {n} (σ : Permutation n n) ε (x y : Word n) →
  dist (signed σ ε x) (signed σ ε y) ≡ dist x y
dist-signed-permutation σ ε x y =
  trans (sum-cong (λ i → cong ∣_∣ (sym (signed-⊖ σ ε x y i)))) (weight-signed-permutation σ ε (x ⊖ y))
