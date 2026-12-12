{-# OPTIONS --safe --without-K #-}
-- Column sums of Krawtchouk values: Σ_x signed x j = 2ⁿ·[j = 0].
--
-- signed x 0 = 1 for every x (only v = 0 has weight 0), so the case l = 0
-- of `Combinatorics.KrawtchoukOrthogonality.orthogonal` reads
--   Σ_{x ∈ 𝔽₂ⁿ} signed x j = 2ⁿ·C(n, j)·[j = 0] = 2ⁿ·[j = 0]   (`column-sum`),
-- and grouping by weight, Σ_{A ≤ n} C(n, A)·K_j(A) = 2ⁿ·[j = 0]
-- (`column-sum′`): K₀ is orthogonal to every other Kⱼ.
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes
-- (1977), Ch. 5 §7.
module Combinatorics.KrawtchoukColumnSum where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (Vector; tail; weight; zeros; vectors; choose)
open import Probability.Krawtchouk using (Σ; signed; signed-zero; K; K-zero)
open import Combinatorics.KrawtchoukOrthogonality using (orthogonal; up; krawtchouk-orthogonal′)
open import Data.List.Base using ([]; _∷_)

signed-one : ∀ {n} (x : Vector n) → signed x 0 ≡ 1ℤ
signed-one {zero} x = refl
signed-one {suc n} x = trans (signed-zero (tail x) (x Data.Fin.Base.zero)) (signed-one (tail x))
  where import Data.Fin.Base

private
  Σ-cong : ∀ {X : Set} {f g : X → ℤ} → (∀ x → f x ≡ g x) → ∀ xs → Σ f xs ≡ Σ g xs
  Σ-cong e [] = refl
  Σ-cong e (x ∷ xs) = cong₂ ℤ._+_ (e x) (Σ-cong e xs)

  [_≟0] : ℕ → ℤ
  [ zero ≟0] = 1ℤ
  [ suc j ≟0] = 0ℤ

  tidy : ∀ n j → + choose n j * (if j ≡ᵇ 0 then 1ℤ else 0ℤ) ≡ [ j ≟0]
  tidy n zero = refl
  tidy n (suc j) = ZP.*-zeroʳ (+ choose n (suc j))

column-sum : ∀ n j → Σ (λ x → signed x j) (vectors n) ≡ + (2 ℕ.^ n) * [ j ≟0]
column-sum n j = begin
  Σ (λ x → signed x j) (vectors n)
    ≡⟨ Σ-cong (λ x → sym (trans (cong (signed x j *_) (signed-one x)) (ZP.*-identityʳ _))) (vectors n) ⟩
  Σ (λ x → signed x j * signed x 0) (vectors n)
    ≡⟨ orthogonal j 0 ⟩
  + (2 ℕ.^ n) * (+ choose n j * (if j ≡ᵇ 0 then 1ℤ else 0ℤ))
    ≡⟨ cong (+ (2 ℕ.^ n) *_) (tidy n j) ⟩
  + (2 ℕ.^ n) * [ j ≟0] ∎
  where open ≡-Reasoning

column-sum′ : ∀ n j → up n (λ A → + choose n A * K A (n ℕ.∸ A) j) ≡ + (2 ℕ.^ n) * [ j ≟0]
column-sum′ n j = trans (up-cong n (λ A → cong (λ t → + choose n A * t)
    (sym (trans (cong (K A (n ℕ.∸ A) j *_) (K-zero A (n ℕ.∸ A))) (ZP.*-identityʳ _)))))
  (trans (krawtchouk-orthogonal′ n j 0) (cong (+ (2 ℕ.^ n) *_) (tidy n j)))
  where
  up-cong : ∀ m {f g : ℕ → ℤ} → (∀ A → f A ≡ g A) → up m f ≡ up m g
  up-cong zero e = e 0
  up-cong (suc m) e = cong₂ ℤ._+_ (up-cong m e) (e (suc m))

private
  _ : Σ (λ x → signed x 1) (vectors 3) ≡ 0ℤ
  _ = refl
