{-# OPTIONS --safe --without-K #-}
-- Block matrices with a 1×1 corner, and the sweeps that clear the first
-- column or row:
--   corner x A = [[x, 0], [0, A]],
--   sweep-row q: row (1+i) ← row (1+i) - qᵢ·row 0,
--   sweep-col q: col (1+j) ← col (1+j) - qⱼ·col 0.
-- Equivalences of the lower block lift to the whole matrix.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Corner {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Matrix.Base semiring
open import Matrix.Equivalence R
import Algebra.Properties.Ring ring as RP
import Algebra.Properties.AbelianGroup +-abelianGroup as G
import Algebra.Properties.Monoid.Sum +-monoid as Sum
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)
open import Relation.Binary.Reasoning.Setoid setoid

corner : ∀ {m n} → Carrier → Matrix m n → Matrix (suc m) (suc n)
corner x A zero zero = x
corner x A zero (suc j) = 0#
corner x A (suc i) zero = 0#
corner x A (suc i) (suc j) = A i j

corner-cong : ∀ {m n} {x y} {A B : Matrix m n} → x ≈ y → A ≋ B → corner x A ≋ corner y B
corner-cong e f zero zero = e
corner-cong e f zero (suc j) = refl
corner-cong e f (suc i) zero = refl
corner-cong e f (suc i) (suc j) = f i j

corner-I : ∀ {n} → corner 1# (I {n}) ≋ I
corner-I zero zero = refl
corner-I zero (suc j) = refl
corner-I (suc i) zero = refl
corner-I (suc i) (suc j) = refl

private
  sum-zero : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zero = Sum.sum-replicate-zero

  zeros : ∀ {n} (f : Fin n → Carrier) → (∀ l → f l ≈ 0#) → sum f ≈ 0#
  zeros {n} f e = trans (sum-cong-≋ {n} e) (sum-zero n)

corner-· : ∀ {m k n} x y (A : Matrix m k) (B : Matrix k n) →
  corner x A · corner y B ≋ corner (x * y) (A · B)
corner-· {k = k} x y A B zero zero = trans (+-cong refl (zeros {k} _ (λ l → zeroˡ _))) (+-identityʳ _)
corner-· {k = k} x y A B zero (suc j) =
  trans (+-cong (zeroʳ x) (zeros {k} _ (λ l → zeroˡ _))) (+-identityʳ _)
corner-· {k = k} x y A B (suc i) zero =
  trans (+-cong (zeroˡ y) (zeros {k} _ (λ l → zeroʳ _))) (+-identityˡ _)
corner-· {k = k} x y A B (suc i) (suc j) = trans (+-cong (zeroˡ 0#) refl) (+-identityˡ _)

corner-invertible : ∀ {n} {U : Matrix n n} → Invertible U → Invertible (corner 1# U)
corner-invertible {U = U} u = record
  { inverse = corner 1# (inverse u)
  ; left = ≋-trans (corner-· 1# 1# (inverse u) U) (≋-trans (corner-cong (*-identityˡ 1#) (left u)) corner-I)
  ; right = ≋-trans (corner-· 1# 1# U (inverse u)) (≋-trans (corner-cong (*-identityˡ 1#) (right u)) corner-I)
  }

-- An equivalence of the lower block is an equivalence of the corner matrix.
corner-equivalent : ∀ {m n} x {A B : Matrix m n} → Equivalent A B → Equivalent (corner x A) (corner x B)
corner-equivalent x {A} e = record
  { left-factor = corner 1# (left-factor e)
  ; right-factor = corner 1# (right-factor e)
  ; left-invertible = corner-invertible (left-invertible e)
  ; right-invertible = corner-invertible (right-invertible e)
  ; certificate = ≋-trans (·-cong {B = corner 1# (right-factor e)} (corner-· 1# x (left-factor e) A) ≋-refl)
      (≋-trans (corner-· (1# * x) 1# (left-factor e · A) (right-factor e))
        (corner-cong (trans (*-identityʳ _) (*-identityˡ x)) (certificate e)))
  }

-- Sweeps.
sweep-rows : ∀ {m n} → (Fin m → Carrier) → Matrix (suc m) n → Matrix (suc m) n
sweep-rows q A zero j = A zero j
sweep-rows q A (suc i) j = A (suc i) j + q i * A zero j

sweep-cols : ∀ {m n} → (Fin n → Carrier) → Matrix m (suc n) → Matrix m (suc n)
sweep-cols q A i zero = A i zero
sweep-cols q A i (suc j) = A i (suc j) + q j * A i zero

private
  -- Σ (xₗ + c·yₗ)·zₗ = Σ xₗzₗ + c·Σ yₗzₗ.
  sum-shear : ∀ {k} c (x y z : Fin k → Carrier) →
    sum (λ l → (x l + c * y l) * z l) ≈ sum (λ l → x l * z l) + c * sum (λ l → y l * z l)
  sum-shear {k} c x y z = begin
    sum (λ l → (x l + c * y l) * z l)          ≈⟨ sum-cong-≋ {k} (λ l → trans (distribʳ _ _ _) (+-cong refl (*-assoc _ _ _))) ⟩
    sum (λ l → x l * z l + c * (y l * z l))    ≈⟨ ∑-distrib-+ {k} _ _ ⟩
    sum (λ l → x l * z l) + sum (λ l → c * (y l * z l))
                                               ≈⟨ +-cong refl (*-distribˡ-sum {k} c _) ⟨
    sum (λ l → x l * z l) + c * sum (λ l → y l * z l) ∎

  sum-shear′ : ∀ {k} c (x y z : Fin k → Carrier) →
    sum (λ l → z l * (x l + c * y l)) ≈ sum (λ l → z l * x l) + c * sum (λ l → z l * y l)
  sum-shear′ {k} c x y z = trans (sum-cong-≋ {k} (λ l → *-comm _ _))
    (trans (sum-shear c x y z) (+-cong (sum-cong-≋ {k} (λ l → *-comm _ _)) (*-cong refl (sum-cong-≋ {k} (λ l → *-comm _ _)))))

  cancel : ∀ x y → (x + y) + - y ≈ x
  cancel x y = trans (+-assoc x y (- y)) (trans (+-cong refl (-‿inverseʳ y)) (+-identityʳ x))

  neg-mul : ∀ c y → - c * y ≈ - (c * y)
  neg-mul c y = sym (RP.-‿distribˡ-* c y)

sweep-row : ∀ {m} → (Fin m → Carrier) → RowOp (suc m)
sweep-row {m} q = record
  { act = sweep-rows q ; act⁻¹ = sweep-rows (λ i → - q i)
  ; act-cong = cong q ; act⁻¹-cong = cong (λ i → - q i)
  ; natural = natural q ; natural⁻¹ = natural (λ i → - q i)
  ; undo = λ A → undo q A ; redo = λ A → redo q A
  }
  where
  cong : ∀ q {n} {A B : Matrix (suc m) n} → A ≋ B → sweep-rows q A ≋ sweep-rows q B
  cong q e zero j = e zero j
  cong q e (suc i) j = +-cong (e (suc i) j) (*-cong refl (e zero j))
  natural : ∀ q {k n} (A : Matrix (suc m) k) (B : Matrix k n) → sweep-rows q (A · B) ≋ sweep-rows q A · B
  natural q A B zero j = refl
  natural q A B (suc i) j = sym (sum-shear (q i) (A (suc i)) (A zero) (λ l → B l j))
  undo : ∀ q {n} (A : Matrix (suc m) n) → sweep-rows (λ i → - q i) (sweep-rows q A) ≋ A
  undo q A zero j = refl
  undo q A (suc i) j = trans (+-cong refl (neg-mul _ _)) (cancel _ _)
  redo : ∀ q {n} (A : Matrix (suc m) n) → sweep-rows q (sweep-rows (λ i → - q i) A) ≋ A
  redo q A zero j = refl
  redo q A (suc i) j = trans (+-assoc _ _ _) (trans (+-cong refl
    (trans (+-cong (neg-mul _ _) refl) (-‿inverseˡ _))) (+-identityʳ _))

sweep-col : ∀ {n} → (Fin n → Carrier) → ColOp (suc n)
sweep-col {n} q = record
  { act = sweep-cols q ; act⁻¹ = sweep-cols (λ j → - q j)
  ; act-cong = cong q ; act⁻¹-cong = cong (λ j → - q j)
  ; natural = natural q ; natural⁻¹ = natural (λ j → - q j)
  ; undo = λ A → undo q A ; redo = λ A → redo q A
  }
  where
  cong : ∀ q {m} {A B : Matrix m (suc n)} → A ≋ B → sweep-cols q A ≋ sweep-cols q B
  cong q e i zero = e i zero
  cong q e i (suc j) = +-cong (e i (suc j)) (*-cong refl (e i zero))
  natural : ∀ q {m k} (A : Matrix m k) (B : Matrix k (suc n)) → sweep-cols q (A · B) ≋ A · sweep-cols q B
  natural q A B i zero = refl
  natural q A B i (suc j) = sym (sum-shear′ (q j) (λ l → B l (suc j)) (λ l → B l zero) (A i))
  undo : ∀ q {m} (A : Matrix m (suc n)) → sweep-cols (λ j → - q j) (sweep-cols q A) ≋ A
  undo q A i zero = refl
  undo q A i (suc j) = trans (+-cong refl (neg-mul _ _)) (cancel _ _)
  redo : ∀ q {m} (A : Matrix m (suc n)) → sweep-cols q (sweep-cols (λ j → - q j) A) ≋ A
  redo q A i zero = refl
  redo q A i (suc j) = trans (+-assoc _ _ _) (trans (+-cong refl
    (trans (+-cong (neg-mul _ _) refl) (-‿inverseˡ _))) (+-identityʳ _))
