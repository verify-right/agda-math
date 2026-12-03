{-# OPTIONS --safe --without-K #-}
-- Invertible matrices and certified equivalence U·A·V = B.
-- Each block operation with an inverse block is an invertible matrix,
-- and appending an operation to a certificate updates U (or V) by the
-- same operation, as an algorithm would.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Equivalence {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
import Relation.Binary.PropositionalEquality as E
open import Matrix.Base semiring
open import Matrix.Block R

record Invertible {n} (U : Matrix n n) : Set (r ⊔ ℓ) where
  field
    inverse : Matrix n n
    left : inverse · U ≋ I
    right : U · inverse ≋ I
open Invertible public

-- Products of invertible matrices.
invertible-I : ∀ {n} → Invertible (I {n})
invertible-I = record { inverse = I ; left = ·-identityˡ I ; right = ·-identityˡ I }

invertible-· : ∀ {n} {T U : Matrix n n} → Invertible T → Invertible U → Invertible (T · U)
invertible-· {T = T} {U} t u = record
  { inverse = inverse u · inverse t
  ; left = ≋-trans (·-assoc (inverse u) (inverse t) (T · U))
      (≋-trans (·-cong ≋-refl (≋-sym (·-assoc (inverse t) T U)))
        (≋-trans (·-cong ≋-refl (≋-trans (·-cong (left t) ≋-refl) (·-identityˡ U))) (left u)))
  ; right = ≋-trans (·-assoc T U (inverse u · inverse t))
      (≋-trans (·-cong ≋-refl (≋-sym (·-assoc U (inverse u) (inverse t))))
        (≋-trans (·-cong ≋-refl (≋-trans (·-cong (right u) ≋-refl) (·-identityˡ (inverse t)))) (right t)))
  }

invertible-cong : ∀ {n} {U U′ : Matrix n n} → U ≋ U′ → Invertible U → Invertible U′
invertible-cong e u = record
  { inverse = inverse u
  ; left = ≋-trans (·-cong ≋-refl (≋-sym e)) (left u)
  ; right = ≋-trans (·-cong (≋-sym e) ≋-refl) (right u)
  }

-- G and H are mutually inverse 2×2 blocks.
record Pair : Set (r ⊔ ℓ) where
  field
    forward backward : Block
    back-forth : backward ∘ forward ≈ᴮ one
    forth-back : forward ∘ backward ≈ᴮ one
open Pair public

flip : Pair → Pair
flip P = record { forward = backward P ; backward = forward P ; back-forth = forth-back P ; forth-back = back-forth P }

-- The matrix of a row operation, as an invertible matrix.
rows-invertible : ∀ {n} (P : Pair) {p q : Fin n} → p E.≢ q → Invertible (rows (forward P) p q I)
rows-invertible P {p} {q} p≢q = record
  { inverse = rows (backward P) p q I
  ; left = undo (backward P) (forward P) (back-forth P)
  ; right = undo (forward P) (backward P) (forth-back P)
  }
  where
  undo : ∀ H G → H ∘ G ≈ᴮ one → rows H p q I · rows G p q I ≋ I
  undo H G e = ≋-trans (≋-sym (rows-natural H p q I (rows G p q I)))
    (≋-trans (rows-cong H p q (·-identityˡ _)) (rows-inverse H G p≢q e I))

cols-invertible : ∀ {n} (P : Pair) {p q : Fin n} → p E.≢ q → Invertible (cols (forward P) p q I)
cols-invertible P {p} {q} p≢q = record
  { inverse = cols (backward P) p q I
  ; left = undo (forward P) (backward P) (forth-back P)
  ; right = undo (backward P) (forward P) (back-forth P)
  }
  where
  undo : ∀ H G → H ∘ G ≈ᴮ one → cols G p q I · cols H p q I ≋ I
  undo H G e = ≋-trans (≋-sym (cols-natural H p q (cols G p q I) I))
    (≋-trans (cols-cong H p q (·-identityʳ _)) (cols-inverse H G p≢q e I))

-- U·A = B with U invertible.
record RowEquivalent {m n} (A B : Matrix m n) : Set (r ⊔ ℓ) where
  field
    U : Matrix m m
    U-invertible : Invertible U
    row-certificate : U · A ≋ B
open RowEquivalent public

-- U·A·V = B with U, V invertible.
record Equivalent {m n} (A B : Matrix m n) : Set (r ⊔ ℓ) where
  field
    left-factor : Matrix m m
    right-factor : Matrix n n
    left-invertible : Invertible left-factor
    right-invertible : Invertible right-factor
    certificate : left-factor · A · right-factor ≋ B
open Equivalent public

row-refl : ∀ {m n} {A : Matrix m n} → RowEquivalent A A
row-refl = record { U = I ; U-invertible = invertible-I ; row-certificate = ·-identityˡ _ }

row-≋ : ∀ {m n} {A B C : Matrix m n} → RowEquivalent A B → B ≋ C → RowEquivalent A C
row-≋ e f = record { U = U e ; U-invertible = U-invertible e ; row-certificate = ≋-trans (row-certificate e) f }

-- Apply a row operation to B; U is updated by the same operation.
row-step : ∀ {m n} {A B : Matrix m n} (P : Pair) {p q : Fin m} → p E.≢ q →
  RowEquivalent A B → RowEquivalent A (rows (forward P) p q B)
row-step P {p} {q} p≢q e = record
  { U = rows (forward P) p q (U e)
  ; U-invertible = invertible-cong same (invertible-· (rows-invertible P p≢q) (U-invertible e))
  ; row-certificate = ≋-trans (≋-sym (rows-natural (forward P) p q (U e) _))
      (rows-cong (forward P) p q (row-certificate e))
  }
  where
  same : rows (forward P) p q I · U e ≋ rows (forward P) p q (U e)
  same = ≋-trans (≋-sym (rows-natural (forward P) p q I (U e))) (rows-cong (forward P) p q (·-identityˡ _))

row-trans : ∀ {m n} {A B C : Matrix m n} → RowEquivalent A B → RowEquivalent B C → RowEquivalent A C
row-trans {A = A} e f = record
  { U = U f · U e
  ; U-invertible = invertible-· (U-invertible f) (U-invertible e)
  ; row-certificate = ≋-trans (·-assoc (U f) (U e) A) (≋-trans (·-cong ≋-refl (row-certificate e)) (row-certificate f))
  }

refl-equivalent : ∀ {m n} {A : Matrix m n} → Equivalent A A
refl-equivalent = record
  { left-factor = I ; right-factor = I ; left-invertible = invertible-I ; right-invertible = invertible-I
  ; certificate = ≋-trans (·-identityʳ _) (·-identityˡ _) }

equivalent-≋ : ∀ {m n} {A B C : Matrix m n} → Equivalent A B → B ≋ C → Equivalent A C
equivalent-≋ e f = record
  { left-factor = left-factor e ; right-factor = right-factor e
  ; left-invertible = left-invertible e ; right-invertible = right-invertible e
  ; certificate = ≋-trans (certificate e) f }

-- A row equivalence is an equivalence with V = I.
from-rows : ∀ {m n} {A B : Matrix m n} → RowEquivalent A B → Equivalent A B
from-rows e = record
  { left-factor = U e ; right-factor = I ; left-invertible = U-invertible e ; right-invertible = invertible-I
  ; certificate = ≋-trans (·-identityʳ _) (row-certificate e) }

-- Apply a row or a column operation to B.
eq-row-step : ∀ {m n} {A B : Matrix m n} (P : Pair) {p q : Fin m} → p E.≢ q →
  Equivalent A B → Equivalent A (rows (forward P) p q B)
eq-row-step {A = A} P {p} {q} p≢q e = record
  { left-factor = rows (forward P) p q (left-factor e) ; right-factor = right-factor e
  ; left-invertible = invertible-cong same (invertible-· (rows-invertible P p≢q) (left-invertible e))
  ; right-invertible = right-invertible e
  ; certificate = ≋-trans (·-cong (≋-sym (rows-natural (forward P) p q (left-factor e) A)) ≋-refl)
      (≋-trans (≋-sym (rows-natural (forward P) p q (left-factor e · A) (right-factor e)))
        (rows-cong (forward P) p q (certificate e)))
  }
  where
  same : rows (forward P) p q I · left-factor e ≋ rows (forward P) p q (left-factor e)
  same = ≋-trans (≋-sym (rows-natural (forward P) p q I (left-factor e))) (rows-cong (forward P) p q (·-identityˡ _))

eq-col-step : ∀ {m n} {A B : Matrix m n} (P : Pair) {p q : Fin n} → p E.≢ q →
  Equivalent A B → Equivalent A (cols (forward P) p q B)
eq-col-step {A = A} P {p} {q} p≢q e = record
  { left-factor = left-factor e ; right-factor = cols (forward P) p q (right-factor e)
  ; left-invertible = left-invertible e
  ; right-invertible = invertible-cong same (invertible-· (right-invertible e) (cols-invertible P p≢q))
  ; certificate = ≋-trans (≋-sym (cols-natural (forward P) p q (left-factor e · A) (right-factor e)))
      (cols-cong (forward P) p q (certificate e))
  }
  where
  same : right-factor e · cols (forward P) p q I ≋ cols (forward P) p q (right-factor e)
  same = ≋-trans (≋-sym (cols-natural (forward P) p q (right-factor e) I)) (cols-cong (forward P) p q (·-identityʳ _))

-- The row lattice: x is an integral combination cᵀA of the rows of A.
RowSpan : ∀ {m n} → Matrix m n → (Fin n → Carrier) → Set (r ⊔ ℓ)
RowSpan {m} A x = ∃ λ (c : Fin m → Carrier) → ∀ j → sum (λ i → c i * A i j) ≈ x j

span-cong : ∀ {m n} {A B : Matrix m n} {x} → A ≋ B → RowSpan A x → RowSpan B x
span-cong {m} e (c , h) = c , λ j → trans (sum-cong-≋ {m} (λ i → *-cong refl (sym (e i j)))) (h j)

-- A combination of the rows of T·A is a combination of the rows of A.
span-⊆ : ∀ {m k n} (T : Matrix k m) (A : Matrix m n) {x} → RowSpan (T · A) x → RowSpan A x
span-⊆ {m} {k} T A (c , e) = (λ i → sum (λ l → c l * T l i)) , λ j →
  trans (·-assoc {1} (λ _ → c) T A Fin.zero j) (e j)
  where import Data.Fin.Base as Fin

-- Row-equivalent matrices have the same row lattice.
span-to : ∀ {m n} {A B : Matrix m n} → RowEquivalent A B → ∀ {x} → RowSpan A x → RowSpan B x
span-to {A = A} {B} e h = span-⊆ (inverse (U-invertible e)) B (span-cong (≋-sym back) h)
  where
  back : inverse (U-invertible e) · B ≋ A
  back = ≋-trans (·-cong ≋-refl (≋-sym (row-certificate e)))
    (≋-trans (≋-sym (·-assoc (inverse (U-invertible e)) (U e) A)) (≋-trans (·-cong (left (U-invertible e)) ≋-refl) (·-identityˡ A)))

span-from : ∀ {m n} {A B : Matrix m n} → RowEquivalent A B → ∀ {x} → RowSpan B x → RowSpan A x
span-from {A = A} e h = span-⊆ (U e) A (span-cong (≋-sym (row-certificate e)) h)
