{-# OPTIONS --safe --without-K #-}
-- Lower bound for lattice vectors by Gram–Schmidt lengths.
--
-- Let b₀, …, b_{k−1} ∈ ℚⁿ with Gram–Schmidt vectors b*ᵢ and let
-- v = Σᵢ cᵢ bᵢ, where cⱼ² ≥ 1 and cᵢ = 0 for i > j. Then
--   ‖b*ⱼ‖² ≤ ‖v‖²                                         (`lower-bound`).
-- For integer coefficients, a nonzero lattice vector has such a j (its
-- last nonzero coefficient, c_j² ≥ 1), so λ₁(L)² ≥ minⱼ ‖b*ⱼ‖².
-- Proof: ⟨v, b*ⱼ⟩ = cⱼ‖b*ⱼ‖², since ⟨bᵢ, b*ⱼ⟩ = 0 for i < j
-- (`GramSchmidt.input-orthogonal`) and ⟨bⱼ, b*ⱼ⟩ = ‖b*ⱼ‖²
-- (`GramSchmidt.diagonal`); Cauchy–Schwarz (`Algebra.OrderedSums`) gives
-- cⱼ²‖b*ⱼ‖⁴ ≤ ‖v‖²‖b*ⱼ‖², and cancelling ‖b*ⱼ‖² (or ‖b*ⱼ‖² = 0) ends it.
-- Reference: Lenstra, Lenstra, Lovász, "Factoring polynomials with
-- rational coefficients", Math. Ann. 261 (1982), proof of Proposition 1.11;
-- Micciancio–Goldwasser, Complexity of Lattice Problems (2002), Theorem 1.1.
module Lattice.ShortestVector where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _*_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (any?)
import Data.Integer.Properties as ℤP
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Nullary.Decidable using (decidable-stable)
open import Algebra.IntegerRational using (ι; *-homo)
open import Rational.Floor using (ι-mono)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) using (∑-comm)
open import Lattice.Rational
open import Algebra.RationalOrder using (ordered; square-nonneg; cancel)
open import Algebra.OrderedSums QP.+-*-commutativeRing ordered square-nonneg using (cauchy-schwarz)

-- Generic arithmetic step: from N = 0 or c²N ≤ V, with c² ≥ 1, N ≥ 0, V ≥ 0.
private
  conclude : ∀ N c V → 0ℚ ≤ N → 0ℚ ≤ V → 1ℚ ≤ c * c → N ≡ 0ℚ ⊎ c * c * N ≤ V → N ≤ V
  conclude N c V _ V≥0 _ (inj₁ N≡0) = E.subst (_≤ V) (sym N≡0) V≥0
  conclude N c V N≥0 _ one≤ (inj₂ le) = QP.≤-trans
    (E.subst (_≤ c * c * N) (QP.*-identityˡ N) (QP.*-monoʳ-≤-nonNeg N {{ℚ.nonNegative N≥0}} one≤)) le

module _ {k n : ℕ} (b : Fin k → Fin n → ℚ) where

  open Orthogonalize division (dot n) using (input-orthogonal; diagonal)

  combination : (Fin k → ℚ) → Fin n → ℚ
  combination c t = sum (λ i → c i * b i t)

  private
    star = gram-schmidt b
    norm² : (Fin n → ℚ) → ℚ
    norm² u = ⟨ u , u ⟩

    -- ⟨Σ cᵢbᵢ, w⟩ = Σ cᵢ⟨bᵢ, w⟩.
    combination-form : ∀ c w → ⟨ combination c , w ⟩ ≡ sum (λ i → c i * ⟨ b i , w ⟩)
    combination-form c w = begin
      sum (λ t → sum (λ i → c i * b i t) * w t) ≡⟨ sum-cong-≋ {n} (λ t → *-distribʳ-sum (w t) (λ i → c i * b i t)) ⟩
      sum (λ t → sum (λ i → (c i * b i t) * w t)) ≡⟨ ∑-comm {n} {k} (λ t i → (c i * b i t) * w t) ⟩
      sum (λ i → sum (λ t → (c i * b i t) * w t)) ≡⟨ sum-cong-≋ {k} (λ i → trans (sum-cong-≋ {n} (λ t → QP.*-assoc (c i) (b i t) (w t))) (sym (*-distribˡ-sum (c i) (λ t → b i t * w t)))) ⟩
      sum (λ i → c i * ⟨ b i , w ⟩) ∎
      where open E.≡-Reasoning

  -- ⟨v, b*ⱼ⟩ = cⱼ‖b*ⱼ‖² when cᵢ = 0 for i > j.
  projection-last : ∀ c j → (∀ i → toℕ j ℕ.< toℕ i → c i ≡ 0ℚ) →
    ⟨ combination c , star j ⟩ ≡ c j * norm² (star j)
  projection-last c j above = trans (combination-form c (star j))
    (trans (sum-single (λ i → c i * ⟨ b i , star j ⟩) j off)
      (cong (c j *_) (diagonal (anisotropic n) b j)))
    where
    off : ∀ i → i ≢ j → c i * ⟨ b i , star j ⟩ ≡ 0ℚ
    off i i≢j with ℕP.<-cmp (toℕ i) (toℕ j)
    ... | tri< i<j _ _ = trans (cong (c i *_) (input-orthogonal b i (star j)
            (λ l l≤i → orthogonal-ℚ b l j (λ l≡j → ℕP.<-irrefl (cong toℕ l≡j) (ℕP.≤-<-trans l≤i i<j))))) (QP.*-zeroʳ (c i))
    ... | tri≈ _ e _ = Data.Empty.⊥-elim (i≢j (toℕ-injective e))
      where import Data.Empty
    ... | tri> _ _ j<i = trans (cong (_* ⟨ b i , star j ⟩) (above i j<i)) (QP.*-zeroˡ ⟨ b i , star j ⟩)

  lower-bound : ∀ c j → 1ℚ ≤ c j * c j → (∀ i → toℕ j ℕ.< toℕ i → c i ≡ 0ℚ) →
    norm² (star j) ≤ norm² (combination c)
  lower-bound c j one≤ above =
    conclude N (c j) (norm² v) (self-nonneg (star j)) (self-nonneg v) one≤
      (cancel N (c j * c j * N) (norm² v) (self-nonneg (star j)) scaled)
    where
    v = combination c
    N = norm² (star j)
    scaled : N * (c j * c j * N) ≤ N * norm² v
    scaled = E.subst₂ _≤_ (trans (cong (λ x → x * x) (projection-last c j above)) (r₁ (c j) N)) (QP.*-comm (norm² v) N)
      (cauchy-schwarz v (star j))
      where
      r₁ : ∀ a m → (a * m) * (a * m) ≡ m * (a * a * m)
      r₁ = solve-∀

------------------------------------------------------------------------
-- Integer coefficients

-- The last nonzero coefficient of a nonzero integer vector.
last-nonzero : ∀ {k} (c : Fin k → ℤ) → (Σ (Fin k) λ i → c i ≢ ℤ.0ℤ) →
  Σ (Fin k) λ j → c j ≢ ℤ.0ℤ × (∀ l → toℕ j ℕ.< toℕ l → c l ≡ ℤ.0ℤ)
last-nonzero {ℕ.zero} c (() , _)
last-nonzero {ℕ.suc k} c nz = pick c nz (any? (λ l → ¬? (c (suc l) ℤP.≟ ℤ.0ℤ)))
  where
  zero-of : ∀ z → ¬ (z ≢ ℤ.0ℤ) → z ≡ ℤ.0ℤ
  zero-of z h = decidable-stable (z ℤP.≟ ℤ.0ℤ) h
  pick : ∀ {k} (c : Fin (ℕ.suc k) → ℤ) → (Σ (Fin (ℕ.suc k)) λ i → c i ≢ ℤ.0ℤ) →
    Dec (Σ (Fin k) λ l → c (suc l) ≢ ℤ.0ℤ) →
    Σ (Fin (ℕ.suc k)) λ j → c j ≢ ℤ.0ℤ × (∀ l → toℕ j ℕ.< toℕ l → c l ≡ ℤ.0ℤ)
  pick c _ (yes tail) =
    let (j , nzj , above) = last-nonzero (λ l → c (suc l)) tail
    in suc j , nzj , λ { zero () ; (suc l) lt → above l (ℕP.≤-pred lt) }
  pick c (zero , nz0) (no none) = zero , nz0 , λ { zero () ; (suc l) _ → zero-of (c (suc l)) (λ nzl → none (l , nzl)) }
  pick c (suc i , nzi) (no none) = ⊥-elim (none (i , nzi))

private
  -- A nonzero integer has n² ≥ 1.
  square-≥1 : ∀ n → n ≢ ℤ.0ℤ → 1ℚ ≤ ι n * ι n
  square-≥1 n nz = E.subst (1ℚ ≤_) (*-homo n n) (ι-mono (step n nz))
    where
    step : ∀ n → n ≢ ℤ.0ℤ → ℤ.+ 1 ℤ.≤ n ℤ.* n
    step (ℤ.+ 0) nz = ⊥-elim (nz E.refl)
    step ℤ.+[1+ m ] _ = ℤ.+≤+ (ℕ.s≤s ℕ.z≤n)
    step ℤ.-[1+ m ] _ = ℤ.+≤+ (ℕ.s≤s ℕ.z≤n)

-- A nonzero integer combination is at least as long as some b*ⱼ:
-- λ₁(L)² ≥ minⱼ ‖b*ⱼ‖².
integer-lower-bound : ∀ {k n} (b : Fin k → Fin n → ℚ) (c : Fin k → ℤ) → (Σ (Fin k) λ i → c i ≢ ℤ.0ℤ) →
  Σ (Fin k) λ j → ⟨ gram-schmidt b j , gram-schmidt b j ⟩ ≤ ⟨ combination b (λ i → ι (c i)) , combination b (λ i → ι (c i)) ⟩
integer-lower-bound b c nz =
  let (j , nzj , above) = last-nonzero c nz
  in j , lower-bound b (λ i → ι (c i)) j (square-≥1 (c j) nzj) (λ l lt → cong ι (above l lt))
