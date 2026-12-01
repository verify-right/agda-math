{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Negacyclic.Matrix {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; suc; _∸_; _<ᵇ_) renaming (_+_ to _+ℕ_)
open import Data.Bool.Base using (if_then_else_; _∧_; true; false)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Vec.Base using (Vec; lookup)
open import Polynomial.Negacyclic R nf nf-correct
import Algebra.Properties.Monoid.Sum +-monoid as Sum
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add
import Algebra.Properties.AbelianGroup +-abelianGroup as Group
import Algebra.Properties.Ring ring as RingP

entry : ∀ {n} → Vec Carrier n → ℕ → Fin n → Carrier
entry {n} b k j = if (toℕ j <ᵇ suc k) ∧ (k ∸ toℕ j <ᵇ n)
  then at b (k ∸ toℕ j) else 0#

term-entry : ∀ {n} (a b : Vec Carrier n) k j →
  term a b k j ≈ lookup a j * entry b k j
term-entry {n} a b k j with (toℕ j <ᵇ suc k) ∧ (k ∸ toℕ j <ᵇ n)
... | true = refl
... | false = sym (zeroʳ (lookup a j))

matrix : ∀ {n} → Vec Carrier n → Fin n → Fin n → Carrier
matrix {n} b i j = entry b (toℕ i) j + (- entry b (toℕ i +ℕ n) j)

apply : ∀ {n} → (Fin n → Fin n → Carrier) → Vec Carrier n → Fin n → Carrier
apply M a i = sum (λ j → lookup a j * M i j)

sum-minus : ∀ {n} (f g : Fin n → Carrier) →
  sum (λ i → f i + (- g i)) ≈ sum f + (- sum g)
sum-minus {Data.Nat.Base.zero} f g = sym (trans (+-cong refl Group.ε⁻¹≈ε) (+-identityˡ 0#))
sum-minus {suc n} f g = trans (+-cong refl (sum-minus (λ i → f (Data.Fin.Base.suc i)) (λ i → g (Data.Fin.Base.suc i))))
  (trans (Add.interchange (f Data.Fin.Base.zero) (- g Data.Fin.Base.zero) (sum (λ i → f (Data.Fin.Base.suc i))) (- sum (λ i → g (Data.Fin.Base.suc i))))
    (+-cong refl (Group.⁻¹-∙-comm (g Data.Fin.Base.zero) (sum (λ i → g (Data.Fin.Base.suc i))))))

correct : ∀ {n} (a b : Vec Carrier n) (i : Fin n) → apply (matrix b) a i ≈ lookup (mul a b) i
correct {n} a b i = trans (Sum.sum-cong-≋ (λ j → trans (distribˡ (lookup a j) (entry b (toℕ i) j) (- entry b (toℕ i +ℕ n) j)) (+-cong refl (sym (RingP.-‿distribʳ-* (lookup a j) (entry b (toℕ i +ℕ n) j))))))
  (trans (sum-minus {n} (λ j → lookup a j * entry b (toℕ i) j) (λ j → lookup a j * entry b (toℕ i +ℕ n) j))
    (trans (+-cong (sym (Sum.sum-cong-≋ (term-entry a b (toℕ i)))) (-‿cong (sym (Sum.sum-cong-≋ (term-entry a b (toℕ i +ℕ n))))))
      (sym (mul-coefficient a b i))))
