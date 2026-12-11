{-# OPTIONS --safe --without-K #-}
-- Additive energy against sumset size.
--
-- For A, B in a finite abelian group let r(z) = #{(a, b) ∈ A × B : a + b = z}
-- (`representations`) and E = Σ_z r(z)² (`energy`): the number of
-- quadruples (a, b, a′, b′) with a + b = a′ + b′.
--   * Σ_z r(z) = |A|·|B|                        (`representations-total`);
--   * r vanishes off A + B                       (`representations-support`);
--   * (|A|·|B|)² ≤ |A + B|·E                     (`energy-sumset`), i.e. a
--     small sumset forces large energy. Proof: weighted Cauchy–Schwarz
--     (`Algebra.OrderedSums.weighted-cauchy` over ℤ) with weight the
--     indicator of A + B;
--   * E ≤ |A|·|A|·|B|                           (`energy-upper`), since r ≤ |A|.
-- Large energy does not bound |A + B| from above.
-- Reference: Tao and Vu, *Additive Combinatorics* (2006), Section 2.3,
-- Cauchy–Schwarz form of the energy–doubling relation.
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Counting.EnergySumset {n : ℕ} (G : Group n) where

open import Data.Nat.Base as ℕ using (zero; suc; _*_; _+_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_,_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; sum-permute)
open import Counting.FreeOrbits using ([_])
open import Counting.ProductInjection using (Subset; size; sum-scaleˡ; sum-scaleʳ)
open import Counting.RuzsaCovering G using (sumset; Sum; sum-member)
open import Algebra.IntegerRational using (ordered; square-nonneg)
import Algebra.Properties.CommutativeMonoid.Sum ℤP.+-0-commutativeMonoid as ZS
import Algebra.OrderedSums ℤP.+-*-commutativeRing ordered square-nonneg as OS

open Group G using (_∙_; neg; translate; assoc; inverseʳ; identityˡ)

module _ (A B : Subset n) where

  representations : Fin n → ℕ
  representations z = sum (λ a → [ A a ] * [ B (neg a ∙ z) ])

  energy : ℕ
  energy = sum (λ z → representations z * representations z)

  private
    r = representations

    -- Σ_z g(t ∙ z) = Σ_z g(z).
    translate-sum : ∀ t (g : Fin n → ℕ) → sum (λ z → g (t ∙ z)) ≡ sum g
    translate-sum t g = sym (sum-permute g (translate t))

  representations-total : sum r ≡ size A * size B
  representations-total = begin
    sum r                                                   ≡⟨ ∑-comm {n} {n} (λ z a → [ A a ] * [ B (neg a ∙ z) ]) ⟩
    sum (λ a → sum (λ z → [ A a ] * [ B (neg a ∙ z) ]))     ≡⟨ sum-cong-≋ {n} (λ a → trans (sum-scaleˡ [ A a ] (λ z → [ B (neg a ∙ z) ])) (cong ([ A a ] *_) (translate-sum (neg a) (λ z → [ B z ])))) ⟩
    sum (λ a → [ A a ] * size B)                            ≡⟨ sum-scaleʳ (λ a → [ A a ]) (size B) ⟩
    size A * size B                                         ∎
    where open ≡-Reasoning

  private
    -- a ∙ (neg a ∙ z) = z
    shift : ∀ a z → a ∙ (neg a ∙ z) ≡ z
    shift a z = trans (sym (assoc a (neg a) z)) (trans (cong (_∙ z) (inverseʳ a)) (identityˡ z))

    term-zero : ∀ z → sumset A B z ≡ false → ∀ a → [ A a ] * [ B (neg a ∙ z) ] ≡ 0
    term-zero z off a with A a in pa | B (neg a ∙ z) in pb
    ... | false | _ = refl
    ... | true | false = refl
    ... | true | true with () ← trans (sym (sum-member (a , neg a ∙ z , pa , pb , shift a z))) off

    sum-zero : ∀ {m} (f : Fin m → ℕ) → (∀ i → f i ≡ 0) → sum f ≡ 0
    sum-zero {zero} f h = refl
    sum-zero {suc m} f h = cong₂ _+_ (h F.zero) (sum-zero (λ i → f (F.suc i)) (λ i → h (F.suc i)))

    Σ-mono : ∀ {m} {f g : Fin m → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
    Σ-mono {zero} _ = ℕ.z≤n
    Σ-mono {suc m} h = ℕP.+-mono-≤ (h F.zero) (Σ-mono (λ i → h (F.suc i)))

  -- r vanishes off A + B.
  representations-support : ∀ z → representations z * [ sumset A B z ] ≡ representations z
  representations-support z with sumset A B z in off
  ... | true = ℕP.*-identityʳ _
  ... | false = trans (ℕP.*-zeroʳ (representations z)) (sym (sum-zero _ (term-zero z off)))

  private
    S = sumset A B

    -- The ℕ → ℤ embedding commutes with finite sums.
    ι-sum : ∀ {m} (f : Fin m → ℕ) → + sum f ≡ ZS.sum (λ i → + f i)
    ι-sum {zero} f = refl
    ι-sum {suc m} f = trans (ℤP.pos-+ (f F.zero) (sum (λ i → f (F.suc i)))) (cong (λ s → (+ f F.zero) ℤ.+ s) (ι-sum (λ i → f (F.suc i))))

    w x : Fin n → ℤ
    w z = + [ S z ]
    x z = + r z

    wx : ∀ z → w z ℤ.* x z ≡ + r z
    wx z = trans (sym (ℤP.pos-* [ S z ] (r z))) (cong +_ (trans (ℕP.*-comm [ S z ] (r z)) (representations-support z)))

    wxx : ∀ z → w z ℤ.* (x z ℤ.* x z) ≡ + (r z * r z)
    wxx z = trans (cong (w z ℤ.*_) (sym (ℤP.pos-* (r z) (r z)))) (trans (sym (ℤP.pos-* [ S z ] (r z * r z)))
      (cong +_ (trans (sym (ℕP.*-assoc [ S z ] (r z) (r z))) (cong (_* r z) (trans (ℕP.*-comm [ S z ] (r z)) (representations-support z))))))

    w-nonneg : ∀ z → ℤ.0ℤ ℤ.≤ w z
    w-nonneg z = ℤ.+≤+ ℕ.z≤n

  energy-sumset : (size A * size B) * (size A * size B) ≤ size (sumset A B) * energy
  energy-sumset = ℤP.drop‿+≤+ (subst₂ ℤ._≤_ lhs rhs (OS.weighted-cauchy w x w-nonneg))
    where
    total : ZS.sum (λ z → w z ℤ.* x z) ≡ + (size A * size B)
    total = trans (ZS.sum-cong-≋ {n} wx) (trans (sym (ι-sum r)) (cong +_ representations-total))
    lhs : ZS.sum (λ z → w z ℤ.* x z) ℤ.* ZS.sum (λ z → w z ℤ.* x z) ≡ + ((size A * size B) * (size A * size B))
    lhs = trans (cong₂ ℤ._*_ total total) (sym (ℤP.pos-* (size A * size B) (size A * size B)))
    rhs : ZS.sum w ℤ.* ZS.sum (λ z → w z ℤ.* (x z ℤ.* x z)) ≡ + (size S * energy)
    rhs = trans (cong₂ ℤ._*_ (sym (ι-sum (λ z → [ S z ]))) (trans (ZS.sum-cong-≋ {n} wxx) (sym (ι-sum (λ z → r z * r z)))))
      (sym (ℤP.pos-* (size S) energy))

  representations-≤ : ∀ z → representations z ≤ size A
  representations-≤ z = Σ-mono (λ a → bound (A a) (B (neg a ∙ z)))
    where
    bound : ∀ p q → [ p ] * [ q ] ≤ [ p ]
    bound false q = ℕ.z≤n
    bound true false = ℕ.z≤n
    bound true true = ℕP.≤-refl

  energy-upper : energy ≤ size A * (size A * size B)
  energy-upper = ℕP.≤-trans (Σ-mono (λ z → ℕP.*-monoˡ-≤ (r z) (representations-≤ z)))
    (ℕP.≤-reflexive (trans (sum-scaleˡ (size A) r) (cong (size A *_) representations-total)))
