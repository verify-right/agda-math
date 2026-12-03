{-# OPTIONS --safe --without-K #-}
-- Hermite normal form of integer matrices of any shape and rank, by row
-- operations. `hermite A` returns H with a certificate U·A = H (U
-- invertible over ℤ), so H has the same row lattice as A, and a proof
-- that H is in Hermite normal form: row echelon form with positive
-- pivots, zero below each pivot, and entries above each pivot reduced
-- into [0, pivot).
module Integer.Hermite where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_%ℕ_; _/ℕ_; n%ℕd<d; a≡a%ℕn+[a/ℕn]*n)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Integer.Operations
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Block ZP.+-*-commutativeRing using (rows; scale-rows; pick-other; pick-q)
open import Matrix.Equivalence ZP.+-*-commutativeRing
open import Matrix.Corner ZP.+-*-commutativeRing

-- Pivot positions: a column and the pivot value minus one.
Pivots : ℕ → Set
Pivots n = List (Fin n × ℕ)

shift : ∀ {n} → Fin n × ℕ → Fin (suc n) × ℕ
shift (c , d) = suc c , d

-- Every entry of r above a pivot (c, d) lies in [0, d + 1).
Reduced : ∀ {n} → (Fin n → ℤ) → Pivots n → Set
Reduced r = All (λ { (c , d) → ∃ λ k → k < suc d × r c ≡ + k })

data Hermite : ∀ {m n} → Matrix m n → Pivots n → Set where
  no-rows : ∀ {n} (A : Matrix 0 n) → Hermite A []
  no-cols : ∀ {m} (A : Matrix m 0) → Hermite A []
  zero-column : ∀ {m n} {A : Matrix m (suc n)} {ps} →
    (∀ i → A i zero ≡ + 0) → Hermite (drop-col A) ps → Hermite A (map shift ps)
  pivot-row : ∀ {m n} {A : Matrix (suc m) (suc n)} {ps} (d : ℕ) →
    A zero zero ≡ + suc d → (∀ i → A (suc i) zero ≡ + 0) →
    Hermite (lower A) ps → Reduced (λ j → A zero (suc j)) ps → Hermite A ((zero , d) ∷ map shift ps)

record Result {m n} (A : Matrix m n) : Set where
  field
    H : Matrix m n
    row-equivalent : RowEquivalent A H
    pivots : Pivots n
    normal : Hermite H pivots
open Result public

------------------------------------------------------------------------
-- Reducing a row against a matrix in Hermite form.

reduced-cong : ∀ {n} {r s : Fin n → ℤ} {ps} → (∀ j → r j ≡ s j) → Reduced r ps → Reduced s ps
reduced-cong e = All.map (λ { (k , k<d , rc) → k , k<d , trans (sym (e _)) rc })

private
  combine : ∀ {m n} → (Fin m → ℤ) → Matrix m n → (Fin n → ℤ) → Fin n → ℤ
  combine c H r j = r j ℤ.+ sum (λ i → c i ℤ.* H i j)

  assoc₃ : ∀ a b c → a ℤ.+ (b ℤ.+ c) ≡ (a ℤ.+ b) ℤ.+ c
  assoc₃ = solve-∀

  remainder : ∀ x d → x ℤ.+ ((- (x /ℕ suc d)) ℤ.* + suc d ℤ.+ + 0) ≡ + (x %ℕ suc d)
  remainder x d = trans (cong (λ y → y ℤ.+ ((- (x /ℕ suc d)) ℤ.* + suc d ℤ.+ + 0)) (a≡a%ℕn+[a/ℕn]*n x (suc d)))
    (l (+ (x %ℕ suc d)) (x /ℕ suc d) (+ suc d))
    where
    l : ∀ r q d → (r ℤ.+ q ℤ.* d) ℤ.+ ((- q) ℤ.* d ℤ.+ + 0) ≡ r
    l = solve-∀

  sum-zeros : ∀ {m} (c : Fin m → ℤ) (f : Fin m → ℤ) → (∀ i → f i ≡ + 0) → sum (λ i → c i ℤ.* f i) ≡ + 0
  sum-zeros {zero} c f z = refl
  sum-zeros {suc m} c f z = trans (cong₂ ℤ._+_ (trans (cong (c zero ℤ.*_) (z zero)) (ZP.*-zeroʳ (c zero)))
    (sum-zeros (λ i → c (suc i)) (λ i → f (suc i)) (λ i → z (suc i)))) refl
    where open E using (cong₂)

-- Coefficients c such that r + Σ cᵢ·(row i of H) is reduced.
reduce-row : ∀ {m n} {H : Matrix m n} {ps} → Hermite H ps → (r : Fin n → ℤ) →
  Σ (Fin m → ℤ) λ c → Reduced (combine c H r) ps
reduce-row (no-rows H) r = (λ ()) , []
reduce-row (no-cols H) r = (λ _ → + 0) , []
reduce-row (zero-column z h) r with reduce-row h (λ j → r (suc j))
... | c , red = c , AllP.map⁺ red
reduce-row {suc m} {H = H} (pivot-row d e z h red₀) r with reduce-row h (λ j → r (suc j) ℤ.+ q ℤ.* H zero (suc j))
  where q = - (r zero /ℕ suc d)
... | c′ , red = c , (r zero %ℕ suc d , n%ℕd<d (r zero) (suc d) , head) ∷ AllP.map⁺ (reduced-cong tail red)
  where
  q = - (r zero /ℕ suc d)
  c : Fin (suc m) → ℤ
  c zero = q
  c (suc i) = c′ i
  head : combine c H r zero ≡ + (r zero %ℕ suc d)
  head = trans (cong (λ y → r zero ℤ.+ (q ℤ.* y ℤ.+ sum (λ i → c′ i ℤ.* H (suc i) zero))) e)
    (trans (cong (λ y → r zero ℤ.+ (q ℤ.* + suc d ℤ.+ y)) (sum-zeros c′ _ z)) (remainder (r zero) d))
  tail : ∀ j → (r (suc j) ℤ.+ q ℤ.* H zero (suc j)) ℤ.+ sum (λ i → c′ i ℤ.* H (suc i) (suc j))
    ≡ combine c H r (suc j)
  tail j = sym (assoc₃ (r (suc j)) (q ℤ.* H zero (suc j)) (sum (λ i → c′ i ℤ.* H (suc i) (suc j))))

------------------------------------------------------------------------
-- Clearing column 0 below row 0 by Bézout steps.

record Cleared {m n} (B : Matrix (suc m) (suc n)) : Set where
  field
    cleared : Matrix (suc m) (suc n)
    to-cleared : RowEquivalent B cleared
    below : ∀ i → cleared (suc i) zero ≡ + 0
open Cleared

private
  bezout-step : ∀ {m n} (B : Matrix (suc m) (suc n)) (i : Fin m) → Matrix (suc m) (suc n)
  bezout-step B i = rows (Pair.forward (bezout-pair _ _ (bezout-of (B zero zero) (B (suc i) zero)))) zero (suc i) B

  bezout-step-op : ∀ {m n} (B : Matrix (suc m) (suc n)) (i : Fin m) → RowOp (suc m)
  bezout-step-op B i = block-row (bezout-pair _ _ (bezout-of (B zero zero) (B (suc i) zero))) {zero} {suc i} (λ ())

  -- Rows below k are already zero in column 0; clear row k.
  clear-from : ∀ {m n} k r → k ℕ.+ r ≡ m → (B : Matrix (suc m) (suc n)) →
    (∀ i → toℕ i < k → B (suc i) zero ≡ + 0) → Cleared B
  clear-from {m} k zero e B done = record
    { cleared = B ; to-cleared = row-refl
    ; below = λ i → done i (subst (toℕ i <_) (trans (sym e) (NP.+-identityʳ k)) (FP.toℕ<n i)) }
  clear-from {m} {n} k (suc r) e B done with clear-from (suc k) r (trans (sym (NP.+-suc k r)) e) B′ done′
    where
    k<m : k < m
    k<m = subst (k <_) e (NP.m<m+n k (s≤s z≤n))
    i₀ = fromℕ< k<m
    B′ = bezout-step B i₀
    at-pivot : ∀ i → i ≡ i₀ → B′ (suc i) zero ≡ + 0
    at-pivot i refl = trans (pick-q zero (suc i₀) (λ ())) (bezout-bottom (bezout-of (B zero zero) (B (suc i₀) zero)))
    done′ : ∀ i → toℕ i < suc k → B′ (suc i) zero ≡ + 0
    done′ i i<sk with toℕ i NP.≟ k
    ... | yes i≡k = at-pivot i (FP.toℕ-injective (trans i≡k (sym (FP.toℕ-fromℕ< k<m))))
    ... | no i≢k =
          trans (pick-other zero (suc i₀) (suc i) (λ ()) (λ eq → i≢k (trans (cong toℕ (FP.suc-injective eq)) (FP.toℕ-fromℕ< k<m))))
            (done i (NP.≤∧≢⇒< (ℕ.s≤s⁻¹ i<sk) i≢k))
  ... | c = record
    { cleared = cleared c
    ; to-cleared = row-trans (row-step (bezout-step-op B (fromℕ< k<m)) row-refl) (to-cleared c)
    ; below = below c }
    where
    k<m : k < m
    k<m = subst (k <_) e (NP.m<m+n k (s≤s z≤n))

clear : ∀ {m n} (B : Matrix (suc m) (suc n)) → Cleared B
clear {m} B = clear-from 0 m refl B (λ i ())

------------------------------------------------------------------------
-- The algorithm.

private
  neg-one : ∀ x → - + 1 ℤ.* x ≡ - x
  neg-one = solve-∀

  -- Make the top-left entry nonnegative.
  record Signed {m n} (B : Matrix (suc m) (suc n)) : Set where
    field
      signed : Matrix (suc m) (suc n)
      to-signed : RowEquivalent B signed
      below′ : ∀ i → signed (suc i) zero ≡ + 0
      top : ℕ
      top≡ : signed zero zero ≡ + top

  sign : ∀ {m n} (B : Matrix (suc m) (suc n)) → (∀ i → B (suc i) zero ≡ + 0) → ∀ x → B zero zero ≡ x → Signed B
  sign B z (+ k) e = record { signed = B ; to-signed = row-refl ; below′ = z ; top = k ; top≡ = e }
  sign B z -[1+ k ] e = record
    { signed = scale-rows (- + 1) zero B
    ; to-signed = row-step (scale-row minus-one zero) row-refl
    ; below′ = z
    ; top = suc k
    ; top≡ = trans (cong (λ y → - + 1 ℤ.* y) e) (neg-one -[1+ k ]) }

hermite : ∀ {m n} (A : Matrix m n) → Result A
hermite {zero} A = record { H = A ; row-equivalent = row-refl ; pivots = [] ; normal = no-rows A }
hermite {suc m} {zero} A = record { H = A ; row-equivalent = row-refl ; pivots = [] ; normal = no-cols A }
hermite {suc m} {suc n} A = finish (Signed.top S) (Signed.top≡ S)
  where
  C = clear A
  S = sign (cleared C) (below C) _ refl
  B = Signed.signed S
  to-B : RowEquivalent A B
  to-B = row-trans (to-cleared C) (Signed.to-signed S)
  finish : ∀ k → B zero zero ≡ + k → Result A
  finish zero e = record
    { H = zero-col (H rec)
    ; row-equivalent = row-trans to-B (drop-lift zeros (row-equivalent rec))
    ; pivots = map shift (pivots rec)
    ; normal = zero-column (λ i → refl) (normal rec) }
    where
    zeros : ∀ i → B i zero ≡ + 0
    zeros zero = e
    zeros (suc i) = Signed.below′ S i
    rec = hermite (drop-col B)
  finish (suc d) e = record
    { H = gather-rows c T
    ; row-equivalent = row-step (gather-row c) (row-trans to-B (lower-lift (Signed.below′ S) (row-equivalent rec)))
    ; pivots = (zero , d) ∷ map shift (pivots rec)
    ; normal = pivot-row d top-entry (λ i → refl) (normal rec) (reduced-cong row (proj₂ R))
    }
    where
    rec = hermite (lower B)
    T = on-top (B zero) (H rec)
    R = reduce-row (normal rec) (λ j → B zero (suc j))
    c = proj₁ R
    top-entry : gather-rows c T zero zero ≡ + suc d
    top-entry = trans (cong₂ ℤ._+_ e (sum-zeros c (λ i → T (suc i) zero) (λ i → refl))) (ZP.+-identityʳ _)
      where open E using (cong₂)
    row : ∀ j → combine c (H rec) (λ j → B zero (suc j)) j ≡ gather-rows c T zero (suc j)
    row j = refl
