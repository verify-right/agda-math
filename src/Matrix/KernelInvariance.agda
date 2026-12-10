{-# OPTIONS --safe --without-K #-}
-- Kernel sizes are invariant under invertible changes of coordinates.
--
-- Let R be a finite commutative ring, encoded by Fin N (`FiniteRing`), and
-- let U, V be invertible (`Matrix.Equivalence.Invertible`, inverses
-- given). For a column x, (UAV)x = 0 exactly if A(Vx) = 0, since U is
-- cancelled by U⁻¹. The map x ↦ Vx is a bijection of Rⁿ with inverse
-- x ↦ V⁻¹x, so the kernels of UAV and A on Rⁿ have the same number of
-- elements (`kernel-invariant`). With a Smith form UAV = D this reduces
-- kernel counts to diagonal ones (`NumberTheory.KernelCount`).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/SharpMinors.lean, proof of
--   `New.Selmer.isLeast_length_matrixKernel` (reduction to the Smith form
--   by invertible row and column operations); here for cardinality.
-- Related: agda-coding-theory 2cc3c3a, src/Coding/AffineFibres.agda
--   (fibres of an 𝔽₂-linear map, via the bijection x ↦ x ⊕ t);
--   agda-probability 5342b92, src/Probability/WordSums.agda,
--   `count-permute` (bijections permuting coordinates only).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.KernelInvariance {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Relation.Nullary using (Dec)
open import Data.Fin.Base using (Fin; zero)
open import Data.Fin.Properties using (all?; _≟_)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.Equivalence R using (Invertible; inverse; left; right)
open import Counting.Finite using (Finite; vectors; count; count-bijection; does-⇔)

-- R with an encoding of its elements by Fin N.
record FiniteRing : Set (c ⊔ ℓ) where
  field
    N : ℕ
    decode : Fin N → Carrier
    encode : Carrier → Fin N
    decode-encode : ∀ x → decode (encode x) ≈ x
    encode-decode : ∀ i → encode (decode i) P.≡ i
    encode-cong : ∀ {x y} → x ≈ y → encode x P.≡ encode y

module _ (F : FiniteRing) where
  open FiniteRing F

  -- Coordinates of a column, and the column with given coordinates.
  column : ∀ {n} → Vec (Fin N) n → Matrix n 1
  column v i _ = decode (lookup v i)

  coordinates : ∀ {n} → Matrix n 1 → Vec (Fin N) n
  coordinates x = tabulate (λ i → encode (x i zero))

  column-coordinates : ∀ {n} (x : Matrix n 1) → column (coordinates x) ≋ x
  column-coordinates x i zero = trans (reflexive (P.cong decode (lookup∘tabulate _ i))) (decode-encode _)

  coordinates-column : ∀ {n} (v : Vec (Fin N) n) → coordinates (column v) P.≡ v
  coordinates-column v = P.trans (tabulate-cong (λ i → encode-decode (lookup v i))) (tabulate∘lookup v)

  coordinates-cong : ∀ {n} {x y : Matrix n 1} → x ≋ y → coordinates x P.≡ coordinates y
  coordinates-cong e = tabulate-cong (λ i → encode-cong (e i zero))

  -- v is in the kernel of A, decided through the encoding.
  Kernel : ∀ {m n} → Matrix m n → Vec (Fin N) n → Set
  Kernel A v = ∀ i → encode ((A · column v) i zero) P.≡ encode 0#

  kernel? : ∀ {m n} (A : Matrix m n) v → Dec (Kernel A v)
  kernel? A v = all? (λ i → encode ((A · column v) i zero) ≟ encode 0#)

  private
    Zero : ∀ {m} → Matrix m 1 → Set ℓ
    Zero y = y ≋ O

    to-zero : ∀ {m n} (A : Matrix m n) v → Kernel A v → Zero (A · column v)
    to-zero A v k i zero = trans (sym (decode-encode _)) (trans (reflexive (P.cong decode (k i))) (decode-encode 0#))

    from-zero : ∀ {m n} (A : Matrix m n) v → Zero (A · column v) → Kernel A v
    from-zero A v z i = encode-cong (z i zero)

    zero-cong : ∀ {m} {y y′ : Matrix m 1} → y ≋ y′ → Zero y → Zero y′
    zero-cong e z = ≋-trans (≋-sym e) z

    times-zero : ∀ {m k} (C : Matrix k m) {y : Matrix m 1} → Zero y → Zero (C · y)
    times-zero C z = ≋-trans (·-cong {A = C} ≋-refl z) (·-zeroʳ C)

  module _ {m n} (A : Matrix m n) {U : Matrix m m} {V : Matrix n n} (u : Invertible U) (v : Invertible V) where

    φ ψ : Vec (Fin N) n → Vec (Fin N) n
    φ w = coordinates (V · column w)
    ψ w = coordinates (inverse v · column w)

    private
      undo : ∀ (S T : Matrix n n) → S · T ≋ I → ∀ w → coordinates (S · column (coordinates (T · column w))) P.≡ w
      undo S T ST w = P.trans (coordinates-cong (≋-trans (·-cong {A = S} ≋-refl (column-coordinates (T · column w)))
        (≋-trans (≋-sym (·-assoc S T (column w))) (≋-trans (·-cong ST (≋-refl {A = column w})) (·-identityˡ (column w)))))) (coordinates-column w)

      -- (UAV)x = U(A(Vx)).
      regroup : ∀ (x : Matrix n 1) → (U · A · V) · x ≋ U · (A · (V · x))
      regroup x = ≋-trans (·-assoc (U · A) V x) (·-assoc U A (V · x))

      -- A(V·column w) and A·column(φ w) agree.
      shift : ∀ w → A · column (φ w) ≋ A · (V · column w)
      shift w = ·-cong {A = A} ≋-refl (column-coordinates (V · column w))

      forward : ∀ w → Kernel (U · A · V) w → Kernel A (φ w)
      forward w k = from-zero A (φ w) (zero-cong (≋-sym (shift w))
        (zero-cong (≋-trans (≋-sym (·-assoc (inverse u) U y)) (≋-trans (·-cong (left u) (≋-refl {A = y})) (·-identityˡ y)))
          (times-zero (inverse u) (zero-cong (regroup (column w)) (to-zero (U · A · V) w k)))))
        where y = A · (V · column w)

      backward : ∀ w → Kernel A (φ w) → Kernel (U · A · V) w
      backward w k = from-zero (U · A · V) w (zero-cong (≋-sym (regroup (column w)))
        (times-zero U (zero-cong (shift w) (to-zero A (φ w) k))))

    kernel-invariant : count (vectors N n) (kernel? (U · A · V)) P.≡ count (vectors N n) (kernel? A)
    kernel-invariant = count-bijection (vectors N n) (kernel? (U · A · V)) (kernel? A) φ ψ
      (undo V (inverse v) (right v)) (undo (inverse v) V (left v))
      (λ w → does-⇔ (forward w) (backward w) (kernel? (U · A · V) w) (kernel? A (φ w)))
