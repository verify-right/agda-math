{-# OPTIONS --safe --without-K #-}
-- Statistical distance of product weights.
--
-- For rational weights w, v on Fin n and w′, v′ on Fin m, the product
-- weight (w ⊗ w′)(i, j) = wᵢ·w′ⱼ lives on Fin (n·m) through `combine`.
-- For a ≥ 0 the ℓ¹ distance factors,
--   ‖w ⊗ a − v ⊗ a‖₁ = ‖w − v‖₁ · Σ a                           (`distance-left`),
-- and by the triangle inequality through v ⊗ w′,
--   ‖w ⊗ w′ − v ⊗ v′‖₁ ≤ ‖w − v‖₁·Σw′ + Σv·‖w′ − v′‖₁           (`distance-product`),
-- so for probability weights SD(w ⊗ w′, v ⊗ v′) ≤ SD(w, v) + SD(w′, v′).
-- Reference: D. A. Levin, Y. Peres, E. L. Wilmer, Markov Chains and Mixing
-- Times, 2nd ed. (2017), Chapter 4 (total variation distance).
module Rational.ProductDistance where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_; ∣_∣)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) using (sum-cong-≋; ∑-comm)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring QP.+-*-commutativeRing) using (sum-combine)
open import Probability.Distance using (distance; distance-triangle)

_⊗_ : ∀ {n m} → (Fin n → ℚ) → (Fin m → ℚ) → Fin (n ℕ.* m) → ℚ
_⊗_ {n} {m} w w′ x = w (proj₁ (remQuot {n} m x)) ℚ.* w′ (proj₂ (remQuot {n} m x))

private
  on-pairs : ∀ {n m} (f : Fin n → Fin m → ℚ) →
    sum {n ℕ.* m} (λ x → f (proj₁ (remQuot {n} m x)) (proj₂ (remQuot {n} m x))) ≡ sum {n} (λ i → sum {m} (λ j → f i j))
  on-pairs {n} {m} f = trans (sum-combine n (λ x → f (proj₁ (remQuot {n} m x)) (proj₂ (remQuot {n} m x))))
    (sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → cong (λ p → f (proj₁ p) (proj₂ p)) (Data.Fin.Properties.remQuot-combine i j))))
    where import Data.Fin.Properties

distance-left : ∀ {n m} (w v : Fin n → ℚ) (a : Fin m → ℚ) → (∀ j → 0ℚ ≤ a j) →
  distance (w ⊗ a) (v ⊗ a) ≡ distance w v ℚ.* sum a
distance-left {n} {m} w v a a≥0 = begin
  sum (λ x → ∣ (w ⊗ a) x ℚ.- (v ⊗ a) x ∣)
    ≡⟨ on-pairs (λ i j → ∣ w i ℚ.* a j ℚ.- v i ℚ.* a j ∣) ⟩
  sum {n} (λ i → sum {m} (λ j → ∣ w i ℚ.* a j ℚ.- v i ℚ.* a j ∣))
    ≡⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → trans (cong ∣_∣ (factor (w i) (v i) (a j)))
         (trans (QP.∣p*q∣≡∣p∣*∣q∣ (w i ℚ.- v i) (a j)) (cong (∣ w i ℚ.- v i ∣ ℚ.*_) (QP.0≤p⇒∣p∣≡p (a≥0 j)))))) ⟩
  sum {n} (λ i → sum {m} (λ j → ∣ w i ℚ.- v i ∣ ℚ.* a j))
    ≡⟨ sum-cong-≋ {n} (λ i → sym (*-distribˡ-sum {m} ∣ w i ℚ.- v i ∣ a)) ⟩
  sum {n} (λ i → ∣ w i ℚ.- v i ∣ ℚ.* sum a)
    ≡⟨ sym (*-distribʳ-sum {n} (sum a) (λ i → ∣ w i ℚ.- v i ∣)) ⟩
  distance w v ℚ.* sum a ∎
  where
  open ≡-Reasoning
  factor : ∀ p q r → p ℚ.* r ℚ.- q ℚ.* r ≡ (p ℚ.- q) ℚ.* r
  factor = solve-∀

-- The same with the factor on the left.
distance-right : ∀ {n m} (a : Fin n → ℚ) (w v : Fin m → ℚ) → (∀ i → 0ℚ ≤ a i) →
  distance (a ⊗ w) (a ⊗ v) ≡ sum a ℚ.* distance w v
distance-right {n} {m} a w v a≥0 = begin
  sum (λ x → ∣ (a ⊗ w) x ℚ.- (a ⊗ v) x ∣)
    ≡⟨ on-pairs (λ i j → ∣ a i ℚ.* w j ℚ.- a i ℚ.* v j ∣) ⟩
  sum {n} (λ i → sum {m} (λ j → ∣ a i ℚ.* w j ℚ.- a i ℚ.* v j ∣))
    ≡⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → trans (cong ∣_∣ (factor (a i) (w j) (v j)))
         (trans (QP.∣p*q∣≡∣p∣*∣q∣ (a i) (w j ℚ.- v j)) (cong (ℚ._* ∣ w j ℚ.- v j ∣) (QP.0≤p⇒∣p∣≡p (a≥0 i)))))) ⟩
  sum {n} (λ i → sum {m} (λ j → a i ℚ.* ∣ w j ℚ.- v j ∣))
    ≡⟨ sum-cong-≋ {n} (λ i → sym (*-distribˡ-sum {m} (a i) (λ j → ∣ w j ℚ.- v j ∣))) ⟩
  sum {n} (λ i → a i ℚ.* distance w v)
    ≡⟨ sym (*-distribʳ-sum {n} (distance w v) a) ⟩
  sum a ℚ.* distance w v ∎
  where
  open ≡-Reasoning
  factor : ∀ r p q → r ℚ.* p ℚ.- r ℚ.* q ≡ r ℚ.* (p ℚ.- q)
  factor = solve-∀

distance-product : ∀ {n m} (w v : Fin n → ℚ) (w′ v′ : Fin m → ℚ) → (∀ j → 0ℚ ≤ w′ j) → (∀ i → 0ℚ ≤ v i) →
  distance (w ⊗ w′) (v ⊗ v′) ≤ distance w v ℚ.* sum w′ ℚ.+ sum v ℚ.* distance w′ v′
distance-product w v w′ v′ w′≥0 v≥0 = QP.≤-trans (distance-triangle (w ⊗ w′) (v ⊗ w′) (v ⊗ v′))
  (QP.≤-reflexive (cong₂ ℚ._+_ (distance-left w v w′ w′≥0) (distance-right v w′ v′ v≥0)))
