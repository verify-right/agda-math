{-# OPTIONS --safe --without-K #-}
-- Gram–Schmidt orthogonalization for a symmetric bilinear form over a
-- commutative ring in which zero is decidable and nonzero elements have
-- inverses (for example ℚ). No square roots are taken: the vectors b*ᵢ
-- are orthogonal but not normalized.
--
--   b*ᵢ = bᵢ − Σ_{j<i} μᵢⱼ b*ⱼ,   μᵢⱼ = ⟨bᵢ, b*ⱼ⟩ / ⟨b*ⱼ, b*ⱼ⟩,
--
-- with μᵢⱼ = 0 when ⟨b*ⱼ, b*ⱼ⟩ = 0. The family b* is pairwise orthogonal
-- when the form is anisotropic: ⟨c, c⟩ = 0 implies ⟨v, c⟩ = 0 for all v.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; yes; no; ¬_)

module Lattice.GramSchmidt {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; inject₁; fromℕ; toℕ)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
import Data.Fin.Properties as FP
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*)
open import Relation.Binary.Reasoning.Setoid setoid

-- Division by nonzero elements, and a decidable zero test.
record Division : Set (r ⊔ ℓ) where
  field
    zero? : ∀ x → Dec (x ≈ 0#)
    inverse : ∀ x → ¬ x ≈ 0# → Carrier
    inverse-right : ∀ x (nz : ¬ x ≈ 0#) → x * inverse x nz ≈ 1#

-- A type of vectors with a symmetric form that is linear in its first
-- argument (hence bilinear).
record Form {v} (V : Set v) : Set (r ⊔ ℓ ⊔ v) where
  infixl 6 _⊕_ _⊖_
  infixr 7 _⊙_
  field
    ⟨_,_⟩ : V → V → Carrier
    _⊕_ _⊖_ : V → V → V
    _⊙_ : Carrier → V → V
    origin : V
    symmetric : ∀ u w → ⟨ u , w ⟩ ≈ ⟨ w , u ⟩
    add : ∀ u v w → ⟨ u ⊕ v , w ⟩ ≈ ⟨ u , w ⟩ + ⟨ v , w ⟩
    subtract : ∀ u v w → ⟨ u ⊖ v , w ⟩ ≈ ⟨ u , w ⟩ - ⟨ v , w ⟩
    scale : ∀ a u w → ⟨ a ⊙ u , w ⟩ ≈ a * ⟨ u , w ⟩
    at-origin : ∀ w → ⟨ origin , w ⟩ ≈ 0#

  vsum : ∀ {k} → (Fin k → V) → V
  vsum {zero} f = origin
  vsum {suc k} f = f zero ⊕ vsum (λ i → f (suc i))

  vsum-form : ∀ {k} (f : Fin k → V) w → ⟨ vsum f , w ⟩ ≈ sum (λ i → ⟨ f i , w ⟩)
  vsum-form {zero} f w = at-origin w
  vsum-form {suc k} f w = trans (add _ _ w) (+-cong refl (vsum-form (λ i → f (suc i)) w))

  Anisotropic : Set (ℓ ⊔ v)
  Anisotropic = ∀ c → ⟨ c , c ⟩ ≈ 0# → ∀ u → ⟨ u , c ⟩ ≈ 0#

  Orthogonal : ∀ {k} → (Fin k → V) → Set ℓ
  Orthogonal c = ∀ i j → i ≢ j → ⟨ c i , c j ⟩ ≈ 0#

------------------------------------------------------------------------
-- Sums with one nonzero term.

sum-zero : ∀ k → sum {k} (λ _ → 0#) ≈ 0#
sum-zero zero = refl
sum-zero (suc k) = trans (+-identityˡ _) (sum-zero k)

sum-single : ∀ {k} (f : Fin k → Carrier) l → (∀ j → j ≢ l → f j ≈ 0#) → sum f ≈ f l
sum-single {suc k} f zero z = trans (+-cong refl (trans (sum-cong-≋ {k} (λ j → z (suc j) (λ ()))) (sum-zero k))) (+-identityʳ _)
sum-single {suc k} f (suc l) z = trans (+-cong (z zero (λ ())) (sum-single (λ j → f (suc j)) l (λ j ne → z (suc j) (λ eq → ne (FP.suc-injective eq)))))
  (+-identityˡ _)

------------------------------------------------------------------------
-- Appending one vector to a family.

module _ {v} {V : Set v} where

  snoc : ∀ {k} → (Fin k → V) → V → Fin (suc k) → V
  snoc {zero} f x zero = x
  snoc {suc k} f x zero = f zero
  snoc {suc k} f x (suc i) = snoc (λ j → f (suc j)) x i

  snoc-old : ∀ {k} (f : Fin k → V) x i → snoc f x (inject₁ i) ≡ f i
  snoc-old {suc k} f x zero = E.refl
  snoc-old {suc k} f x (suc i) = snoc-old (λ j → f (suc j)) x i

  snoc-new : ∀ {k} (f : Fin k → V) x → snoc f x (fromℕ k) ≡ x
  snoc-new {zero} f x = E.refl
  snoc-new {suc k} f x = snoc-new (λ j → f (suc j)) x

-- Every index of Fin (suc k) is either inject₁ j or the last one.
data View (k : ℕ) : Fin (suc k) → Set where
  old : ∀ j → View k (inject₁ j)
  new : View k (fromℕ k)

view : ∀ {k} i → View k i
view {zero} zero = new
view {suc k} zero = old zero
view {suc k} (suc i) with view i
... | old j = old (suc j)
... | new = new

------------------------------------------------------------------------
-- The algorithm.

module Orthogonalize (D : Division) {v} {V : Set v} (F : Form V) where
  open Division D
  open Form F

  -- The coefficient of the projection of u on c.
  coefficient : V → V → Carrier
  coefficient u c with zero? ⟨ c , c ⟩
  ... | yes _ = 0#
  ... | no nz = ⟨ u , c ⟩ * inverse _ nz

  -- u minus its projections on the family c.
  reduce : ∀ {k} → (Fin k → V) → V → V
  reduce c u = u ⊖ vsum (λ j → coefficient u (c j) ⊙ c j)

  gram-schmidt : ∀ {k} → (Fin k → V) → Fin k → V
  gram-schmidt {zero} b ()
  gram-schmidt {suc k} b = snoc star (reduce star (b (fromℕ k)))
    where star = gram-schmidt (λ i → b (inject₁ i))

  -- The coefficients μᵢⱼ of the input in the orthogonal basis.
  μ : ∀ {k} → (Fin k → V) → Fin k → Fin k → Carrier
  μ b i j = coefficient (b i) (gram-schmidt b j)

  projection : Anisotropic → ∀ u c → coefficient u c * ⟨ c , c ⟩ ≈ ⟨ u , c ⟩
  projection a u c with zero? ⟨ c , c ⟩
  ... | yes z = trans (zeroˡ _) (sym (a c z u))
  ... | no nz = trans (*-assoc _ _ _) (trans (*-cong refl (trans (*-comm _ _) (inverse-right _ nz))) (*-identityʳ _))

  -- The reduced vector is orthogonal to every member of an orthogonal family.
  reduce-orthogonal : Anisotropic → ∀ {k} (c : Fin k → V) → Orthogonal c → ∀ u l → ⟨ reduce c u , c l ⟩ ≈ 0#
  reduce-orthogonal a {k} c o u l = begin
    ⟨ reduce c u , c l ⟩                                 ≈⟨ subtract _ _ _ ⟩
    ⟨ u , c l ⟩ - ⟨ vsum (λ j → coefficient u (c j) ⊙ c j) , c l ⟩
      ≈⟨ +-cong refl (-‿cong (trans (vsum-form {k} (λ j → coefficient u (c j) ⊙ c j) (c l)) (sum-cong-≋ {k} (λ j → scale _ _ _)))) ⟩
    ⟨ u , c l ⟩ - sum (λ j → coefficient u (c j) * ⟨ c j , c l ⟩)
      ≈⟨ +-cong refl (-‿cong (sum-single (λ j → coefficient u (c j) * ⟨ c j , c l ⟩) l (λ j ne → trans (*-cong refl (o j l ne)) (zeroʳ _)))) ⟩
    ⟨ u , c l ⟩ - coefficient u (c l) * ⟨ c l , c l ⟩    ≈⟨ +-cong refl (-‿cong (projection a u (c l))) ⟩
    ⟨ u , c l ⟩ - ⟨ u , c l ⟩                            ≈⟨ -‿inverseʳ _ ⟩
    0#                                                   ∎

  -- Gram–Schmidt produces a pairwise orthogonal family.
  orthogonal : Anisotropic → ∀ {k} (b : Fin k → V) → Orthogonal (gram-schmidt b)
  orthogonal a {zero} b ()
  orthogonal a {suc k} b i j ne with view i | view j
  ... | old x | old y = E.subst₂ (λ p q → ⟨ p , q ⟩ ≈ 0#) (E.sym (snoc-old star _ x)) (E.sym (snoc-old star _ y))
          (orthogonal a (λ i → b (inject₁ i)) x y (λ eq → ne (E.cong inject₁ eq)))
    where star = gram-schmidt (λ i → b (inject₁ i))
  ... | old x | new = E.subst₂ (λ p q → ⟨ p , q ⟩ ≈ 0#) (E.sym (snoc-old star _ x)) (E.sym (snoc-new star _))
          (trans (symmetric _ _) (reduce-orthogonal a star (orthogonal a (λ i → b (inject₁ i))) _ x))
    where star = gram-schmidt (λ i → b (inject₁ i))
  ... | new | old y = E.subst₂ (λ p q → ⟨ p , q ⟩ ≈ 0#) (E.sym (snoc-new star _)) (E.sym (snoc-old star _ y))
          (reduce-orthogonal a star (orthogonal a (λ i → b (inject₁ i))) _ y)
    where star = gram-schmidt (λ i → b (inject₁ i))
  ... | new | new = ⊥-elim (ne E.refl)

  -- Reducing u against c does not change ⟨u, w⟩ when w ⟂ c.
  reduce-preserves : ∀ {k} (c : Fin k → V) u w → (∀ l → ⟨ c l , w ⟩ ≈ 0#) → ⟨ reduce c u , w ⟩ ≈ ⟨ u , w ⟩
  reduce-preserves {k} c u w ⊥w = begin
    ⟨ reduce c u , w ⟩ ≈⟨ subtract _ _ _ ⟩
    ⟨ u , w ⟩ - ⟨ vsum (λ j → coefficient u (c j) ⊙ c j) , w ⟩
      ≈⟨ +-cong refl (-‿cong (trans (vsum-form {k} (λ j → coefficient u (c j) ⊙ c j) w)
           (trans (sum-cong-≋ {k} (λ j → trans (scale _ _ _) (trans (*-cong refl (⊥w j)) (zeroʳ _)))) (sum-zero k)))) ⟩
    ⟨ u , w ⟩ - 0# ≈⟨ trans (+-cong refl (sym (-0≈0))) (+-identityʳ _) ⟩
    ⟨ u , w ⟩ ∎
    where
    -0≈0 : 0# ≈ - 0#
    -0≈0 = sym (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))

  -- If w ⟂ b*ₗ for all l ≤ i, then w ⟂ bᵢ: bᵢ lies in the span of
  -- b*₀, …, b*ᵢ. In particular ⟨bᵢ, b*ⱼ⟩ = 0 for i < j.
  input-orthogonal : ∀ {k} (b : Fin k → V) i w →
    (∀ l → toℕ l ℕ.≤ toℕ i → ⟨ gram-schmidt b l , w ⟩ ≈ 0#) → ⟨ b i , w ⟩ ≈ 0#
  input-orthogonal {zero} b () w h
  input-orthogonal {suc k} b i w h with view i
  ... | old x = input-orthogonal (λ l → b (inject₁ l)) x w
        (λ l l≤x → trans (reflexive (E.cong (λ t → ⟨ t , w ⟩) (E.sym (snoc-old star _ l))))
          (h (inject₁ l) (E.subst₂ ℕ._≤_ (E.sym (FP.toℕ-inject₁ l)) (E.sym (FP.toℕ-inject₁ x)) l≤x)))
    where star = gram-schmidt (λ i → b (inject₁ i))
  ... | new = begin
    ⟨ b (fromℕ k) , w ⟩ ≈⟨ sym (reduce-preserves star (b (fromℕ k)) w star⊥) ⟩
    ⟨ reduce star (b (fromℕ k)) , w ⟩ ≈⟨ trans (reflexive (E.cong (λ t → ⟨ t , w ⟩) (E.sym (snoc-new star _)))) (h (fromℕ k) ℕP.≤-refl) ⟩
    0# ∎
    where
    star = gram-schmidt (λ i → b (inject₁ i))
    star⊥ : ∀ l → ⟨ star l , w ⟩ ≈ 0#
    star⊥ l = trans (reflexive (E.cong (λ t → ⟨ t , w ⟩) (E.sym (snoc-old star _ l))))
      (h (inject₁ l) (E.subst (ℕ._≤ toℕ (fromℕ k)) (E.sym (FP.toℕ-inject₁ l))
        (E.subst (toℕ l ℕ.≤_) (E.sym (FP.toℕ-fromℕ k)) (ℕP.<⇒≤ (FP.toℕ<n l)))))

  -- ⟨bᵢ, b*ᵢ⟩ = ⟨b*ᵢ, b*ᵢ⟩.
  diagonal : Anisotropic → ∀ {k} (b : Fin k → V) i → ⟨ b i , gram-schmidt b i ⟩ ≈ ⟨ gram-schmidt b i , gram-schmidt b i ⟩
  diagonal a {zero} b ()
  diagonal a {suc k} b i with view i
  ... | old x = E.subst (λ t → ⟨ b (inject₁ x) , t ⟩ ≈ ⟨ t , t ⟩) (E.sym (snoc-old star _ x)) (diagonal a (λ l → b (inject₁ l)) x)
    where star = gram-schmidt (λ i → b (inject₁ i))
  ... | new = E.subst (λ t → ⟨ b (fromℕ k) , t ⟩ ≈ ⟨ t , t ⟩) (E.sym (snoc-new star _))
      (sym (reduce-preserves star (b (fromℕ k)) (reduce star (b (fromℕ k)))
        (λ l → trans (symmetric _ _) (reduce-orthogonal a star (orthogonal a (λ i → b (inject₁ i))) _ l))))
    where star = gram-schmidt (λ i → b (inject₁ i))

------------------------------------------------------------------------
-- The standard dot product on Rⁿ.

open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; ∑-distrib-+)
open import Matrix.Ring ring using (sum-neg)

dot : ∀ n → Form (Fin n → Carrier)
dot n = record
  { ⟨_,_⟩ = λ u w → sum (λ i → u i * w i)
  ; _⊕_ = λ u w i → u i + w i
  ; _⊖_ = λ u w i → u i - w i
  ; _⊙_ = λ a u i → a * u i
  ; origin = λ _ → 0#
  ; symmetric = λ u w → sum-cong-≋ {n} (λ i → *-comm _ _)
  ; add = λ u v w → trans (sum-cong-≋ {n} (λ i → distribʳ _ _ _)) (∑-distrib-+ {n} _ _)
  ; subtract = λ u v w → trans (sum-cong-≋ {n} (λ i → trans (distribʳ _ _ _) (+-cong refl (sym (-‿distribˡ-* _ _)))))
      (trans (∑-distrib-+ {n} _ _) (+-cong refl (sum-neg {n} _)))
  ; scale = λ a u w → trans (sum-cong-≋ {n} (λ i → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} a _))
  ; at-origin = λ w → trans (sum-cong-≋ {n} (λ i → zeroˡ _)) (sum-zero n)
  }
