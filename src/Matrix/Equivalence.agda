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

-- An invertible operation on the rows of m-row matrices that commutes
-- with right multiplication; it is left multiplication by act I.
record RowOp (m : ℕ) : Set (r ⊔ ℓ) where
  field
    act act⁻¹ : ∀ {n} → Matrix m n → Matrix m n
    act-cong : ∀ {n} {A B : Matrix m n} → A ≋ B → act A ≋ act B
    act⁻¹-cong : ∀ {n} {A B : Matrix m n} → A ≋ B → act⁻¹ A ≋ act⁻¹ B
    natural : ∀ {k n} (A : Matrix m k) (B : Matrix k n) → act (A · B) ≋ act A · B
    natural⁻¹ : ∀ {k n} (A : Matrix m k) (B : Matrix k n) → act⁻¹ (A · B) ≋ act⁻¹ A · B
    undo : ∀ {n} (A : Matrix m n) → act⁻¹ (act A) ≋ A
    redo : ∀ {n} (A : Matrix m n) → act (act⁻¹ A) ≋ A

-- The same for columns: right multiplication by act I.
record ColOp (n : ℕ) : Set (r ⊔ ℓ) where
  field
    act act⁻¹ : ∀ {m} → Matrix m n → Matrix m n
    act-cong : ∀ {m} {A B : Matrix m n} → A ≋ B → act A ≋ act B
    act⁻¹-cong : ∀ {m} {A B : Matrix m n} → A ≋ B → act⁻¹ A ≋ act⁻¹ B
    natural : ∀ {m k} (A : Matrix m k) (B : Matrix k n) → act (A · B) ≋ A · act B
    natural⁻¹ : ∀ {m k} (A : Matrix m k) (B : Matrix k n) → act⁻¹ (A · B) ≋ A · act⁻¹ B
    undo : ∀ {m} (A : Matrix m n) → act⁻¹ (act A) ≋ A
    redo : ∀ {m} (A : Matrix m n) → act (act⁻¹ A) ≋ A

module _ {m} (O : RowOp m) where
  open RowOp O

  -- act A = act I · A.
  as-product : ∀ {n} (A : Matrix m n) → act A ≋ act I · A
  as-product A = ≋-trans (act-cong (≋-sym (·-identityˡ A))) (natural I A)

  row-invertible : Invertible (act I)
  row-invertible = record
    { inverse = act⁻¹ I
    ; left = ≋-trans (≋-sym (natural⁻¹ I (act I))) (≋-trans (act⁻¹-cong (·-identityˡ _)) (undo I))
    ; right = ≋-trans (≋-sym (natural I (act⁻¹ I))) (≋-trans (act-cong (·-identityˡ _)) (redo I))
    }

module _ {n} (O : ColOp n) where
  open ColOp O

  col-as-product : ∀ {m} (A : Matrix m n) → act A ≋ A · act I
  col-as-product A = ≋-trans (act-cong (≋-sym (·-identityʳ A))) (natural A I)

  col-invertible : Invertible (act I)
  col-invertible = record
    { inverse = act⁻¹ I
    ; left = ≋-trans (≋-sym (natural (act⁻¹ I) I)) (≋-trans (act-cong (·-identityʳ _)) (redo I))
    ; right = ≋-trans (≋-sym (natural⁻¹ (act I) I)) (≋-trans (act⁻¹-cong (·-identityʳ _)) (undo I))
    }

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

row-trans : ∀ {m n} {A B C : Matrix m n} → RowEquivalent A B → RowEquivalent B C → RowEquivalent A C
row-trans {A = A} e f = record
  { U = U f · U e
  ; U-invertible = invertible-· (U-invertible f) (U-invertible e)
  ; row-certificate = ≋-trans (·-assoc (U f) (U e) A) (≋-trans (·-cong ≋-refl (row-certificate e)) (row-certificate f))
  }

-- Apply a row operation to B; U is updated by the same operation.
row-step : ∀ {m n} {A B : Matrix m n} (O : RowOp m) → RowEquivalent A B → RowEquivalent A (RowOp.act O B)
row-step O e = record
  { U = act (U e)
  ; U-invertible = invertible-cong (≋-sym (as-product O (U e))) (invertible-· (row-invertible O) (U-invertible e))
  ; row-certificate = ≋-trans (≋-sym (natural (U e) _)) (act-cong (row-certificate e))
  }
  where open RowOp O

refl-equivalent : ∀ {m n} {A : Matrix m n} → Equivalent A A
refl-equivalent = record
  { left-factor = I ; right-factor = I ; left-invertible = invertible-I ; right-invertible = invertible-I
  ; certificate = ≋-trans (·-identityʳ _) (·-identityˡ _) }

equivalent-≋ : ∀ {m n} {A B C : Matrix m n} → Equivalent A B → B ≋ C → Equivalent A C
equivalent-≋ e f = record
  { left-factor = left-factor e ; right-factor = right-factor e
  ; left-invertible = left-invertible e ; right-invertible = right-invertible e
  ; certificate = ≋-trans (certificate e) f }

eq-trans : ∀ {m n} {A B C : Matrix m n} → Equivalent A B → Equivalent B C → Equivalent A C
eq-trans {A = A} e f = record
  { left-factor = left-factor f · left-factor e
  ; right-factor = right-factor e · right-factor f
  ; left-invertible = invertible-· (left-invertible f) (left-invertible e)
  ; right-invertible = invertible-· (right-invertible e) (right-invertible f)
  ; certificate = ≋-trans (≋-sym (·-assoc (Uf · Ue · A) Ve Vf))
      (≋-trans (·-cong (≋-trans (·-cong (·-assoc Uf Ue A) ≋-refl) (·-assoc Uf (Ue · A) Ve)) ≋-refl)
        (≋-trans (·-cong (·-cong ≋-refl (certificate e)) ≋-refl) (certificate f)))
  }
  where
  Ue = left-factor e
  Ve = right-factor e
  Uf = left-factor f
  Vf = right-factor f

-- A row equivalence is an equivalence with V = I.
from-rows : ∀ {m n} {A B : Matrix m n} → RowEquivalent A B → Equivalent A B
from-rows e = record
  { left-factor = U e ; right-factor = I ; left-invertible = U-invertible e ; right-invertible = invertible-I
  ; certificate = ≋-trans (·-identityʳ _) (row-certificate e) }

eq-row-step : ∀ {m n} {A B : Matrix m n} (O : RowOp m) → Equivalent A B → Equivalent A (RowOp.act O B)
eq-row-step {A = A} O e = record
  { left-factor = act (left-factor e) ; right-factor = right-factor e
  ; left-invertible = invertible-cong (≋-sym (as-product O (left-factor e))) (invertible-· (row-invertible O) (left-invertible e))
  ; right-invertible = right-invertible e
  ; certificate = ≋-trans (·-cong (≋-sym (natural (left-factor e) A)) ≋-refl)
      (≋-trans (≋-sym (natural (left-factor e · A) (right-factor e))) (act-cong (certificate e)))
  }
  where open RowOp O

eq-col-step : ∀ {m n} {A B : Matrix m n} (O : ColOp n) → Equivalent A B → Equivalent A (ColOp.act O B)
eq-col-step {A = A} O e = record
  { left-factor = left-factor e ; right-factor = act (right-factor e)
  ; left-invertible = left-invertible e
  ; right-invertible = invertible-cong (≋-sym (col-as-product O (right-factor e))) (invertible-· (right-invertible e) (col-invertible O))
  ; certificate = ≋-trans (≋-sym (natural (left-factor e · A) (right-factor e))) (act-cong (certificate e))
  }
  where open ColOp O

-- Instances: block operations on two rows or columns, and scalings.
record Pair : Set (r ⊔ ℓ) where
  field
    forward backward : Block
    back-forth : backward ∘ forward ≈ᴮ one
    forth-back : forward ∘ backward ≈ᴮ one
open Pair public

block-row : ∀ {m} (P : Pair) {p q : Fin m} → p E.≢ q → RowOp m
block-row P {p} {q} p≢q = record
  { act = rows (forward P) p q ; act⁻¹ = rows (backward P) p q
  ; act-cong = rows-cong (forward P) p q ; act⁻¹-cong = rows-cong (backward P) p q
  ; natural = rows-natural (forward P) p q ; natural⁻¹ = rows-natural (backward P) p q
  ; undo = rows-inverse (backward P) (forward P) p≢q (back-forth P)
  ; redo = rows-inverse (forward P) (backward P) p≢q (forth-back P)
  }

block-col : ∀ {n} (P : Pair) {p q : Fin n} → p E.≢ q → ColOp n
block-col P {p} {q} p≢q = record
  { act = cols (forward P) p q ; act⁻¹ = cols (backward P) p q
  ; act-cong = cols-cong (forward P) p q ; act⁻¹-cong = cols-cong (backward P) p q
  ; natural = cols-natural (forward P) p q ; natural⁻¹ = cols-natural (backward P) p q
  ; undo = cols-inverse (backward P) (forward P) p≢q (back-forth P)
  ; redo = cols-inverse (forward P) (backward P) p≢q (forth-back P)
  }

record Unit : Set (r ⊔ ℓ) where
  field
    unit unit⁻¹ : Carrier
    unit-left : unit⁻¹ * unit ≈ 1#
    unit-right : unit * unit⁻¹ ≈ 1#
open Unit public

scale-row : ∀ {m} (u : Unit) (p : Fin m) → RowOp m
scale-row u p = record
  { act = scale-rows (unit u) p ; act⁻¹ = scale-rows (unit⁻¹ u) p
  ; act-cong = scale-rows-cong (unit u) p ; act⁻¹-cong = scale-rows-cong (unit⁻¹ u) p
  ; natural = scale-rows-natural (unit u) p ; natural⁻¹ = scale-rows-natural (unit⁻¹ u) p
  ; undo = scale-rows-inverse (unit u) (unit⁻¹ u) p (unit-left u)
  ; redo = scale-rows-inverse (unit⁻¹ u) (unit u) p (unit-right u)
  }

scale-col : ∀ {n} (u : Unit) (p : Fin n) → ColOp n
scale-col u p = record
  { act = scale-cols (unit u) p ; act⁻¹ = scale-cols (unit⁻¹ u) p
  ; act-cong = scale-cols-cong (unit u) p ; act⁻¹-cong = scale-cols-cong (unit⁻¹ u) p
  ; natural = scale-cols-natural (unit u) p ; natural⁻¹ = scale-cols-natural (unit⁻¹ u) p
  ; undo = scale-cols-inverse (unit u) (unit⁻¹ u) p (unit-left u)
  ; redo = scale-cols-inverse (unit⁻¹ u) (unit u) p (unit-right u)
  }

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
