{-# OPTIONS --safe --without-K #-}
-- Orthogonal projection coefficients over ordered discrete fields, and
-- Hadamard's inequality there.
--
-- Assumptions beyond `Matrix.Hadamard`: the order is antisymmetric, and
-- every element is zero or invertible, decidably (`zero-or-unit`). ℚ is an
-- instance.
--
-- `projection x y` returns c with ⟨y + c·x, x⟩ = 0:
--   * if ‖x‖² is invertible with inverse n, then c = −⟨y, x⟩·n;
--   * if ‖x‖² = 0, then every coordinate of x is 0 (`null`), so c = 0 works.
--     A sum of nonnegative terms bounds each term, antisymmetry makes each
--     square zero, and x² = 0 forces x = 0 in a field.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Data.Product.Base using (Σ)
open import Data.Sum.Base using (_⊎_)
module Matrix.HadamardField {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x))
  (antisym : let open CommutativeRing R in ∀ {x y} → Ordered._≤_ O x y → Ordered._≤_ O y x → x ≈ y)
  (zero-or-unit : let open CommutativeRing R in ∀ x → x ≈ 0# ⊎ Σ Carrier (λ y → x * y ≈ 1#)) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Matrix.Determinant R using (Row)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)
open import Matrix.Hadamard R O square-nonneg public

private
  variable k : ℕ

  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {zero} h = ≤-refl
  sum-nonneg {suc n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h fzero) (sum-nonneg (λ i → h (fsuc i))))

  -- One nonnegative term is at most the whole sum.
  term-le : ∀ {n} (f : Fin n → Carrier) → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ sum f
  term-le f h fzero = ≤-trans (≤-reflexive (sym (+-identityʳ _))) (+-mono ≤-refl (sum-nonneg (λ i → h (fsuc i))))
  term-le f h (fsuc i) = ≤-trans (≤-reflexive (sym (+-identityˡ _))) (+-mono (h fzero) (term-le (λ i → f (fsuc i)) (λ i → h (fsuc i)) i))

  square-zero : ∀ {x} → x * x ≈ 0# → x ≈ 0#
  square-zero {x} e with zero-or-unit x
  ... | inj₁ z = z
  ... | inj₂ (y , xy) = begin
    x               ≈⟨ trans (sym (*-identityʳ x)) (*-congˡ (sym xy)) ⟩
    x * (x * y)     ≈⟨ sym (*-assoc x x y) ⟩
    x * x * y       ≈⟨ *-congʳ e ⟩
    0# * y          ≈⟨ zeroˡ y ⟩
    0# ∎

  sum-zero : ∀ {n} (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum f ≈ 0#
  sum-zero {zero} f z = refl
  sum-zero {suc n} f z = trans (+-cong (z fzero) (sum-zero (λ i → f (fsuc i)) (λ i → z (fsuc i)))) (+-identityʳ 0#)

null : (x : Row k) → dot x x ≈ 0# → ∀ l → x l ≈ 0#
null x e l = square-zero (antisym (≤-trans (term-le (λ l → x l * x l) (λ l → square-nonneg (x l)) l) (≤-reflexive e))
                                  (square-nonneg (x l)))

-- ⟨y + c·x, z⟩ = ⟨y, z⟩ + c·⟨x, z⟩.
dot-shear : (y x z : Row k) (c : Carrier) → dot (λ l → y l + c * x l) z ≈ dot y z + c * dot x z
dot-shear {k} y x z c = trans (sum-cong-≋ {k} (λ l → solve 4 (λ y c x z → (y :+ c :* x) :* z := y :* z :+ c :* (x :* z)) refl (y l) c (x l) (z l)))
  (trans (∑-distrib-+ {k} _ _) (+-congˡ (sym (*-distribˡ-sum {k} c _))))

projection : Projection
projection x y with zero-or-unit (dot x x)
... | inj₁ e = 0# , sum-zero _ (λ l → trans (*-congˡ (null x e l)) (zeroʳ _))
... | inj₂ (n , xn) = - (dot y x * n) , (begin
  dot (λ l → y l + - (dot y x * n) * x l) x
    ≈⟨ dot-shear y x x _ ⟩
  dot y x + - (dot y x * n) * dot x x
    ≈⟨ solve 3 (λ p n N → p :+ (:- (p :* n)) :* N := p :+ (:- p) :* (N :* n)) refl (dot y x) n (dot x x) ⟩
  dot y x + - dot y x * (dot x x * n)
    ≈⟨ +-congˡ (trans (*-congˡ xn) (*-identityʳ _)) ⟩
  dot y x + - dot y x
    ≈⟨ -‿inverseʳ _ ⟩
  0# ∎)
