{-# OPTIONS --safe --without-K #-}
-- Square matrices over a semiring form a semiring.
--
-- Addition is entrywise (`_⊞_`), with zero matrix O. The product, identity
-- and their monoid laws come from `Matrix.Base`; this module adds the
-- distributive laws (`·-distribˡ`, `·-distribʳ`) and O·A = O (`·-zeroˡ`),
-- and packages n × n matrices as a standard-library `Semiring`
-- (`semiring n`). Semiring-generic results (powers, the binomial theorem
-- for commuting elements, nilpotent sums) then apply to matrices.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Springer GTM 211, 2002,
--   Chapter XIII, §1 (matrix rings).
open import Algebra.Bundles using (Semiring)
module Matrix.Semiring {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Matrix.Base R public

infixl 6 _⊞_
_⊞_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(A ⊞ B) i j = A i j + B i j

·-distribˡ : ∀ {m k n} (A : Matrix m k) (B C : Matrix k n) → A · (B ⊞ C) ≋ A · B ⊞ A · C
·-distribˡ {k = k} A B C i j = trans (sum-cong-≋ {k} (λ l → distribˡ (A i l) (B l j) (C l j))) (∑-distrib-+ {k} _ _)

·-distribʳ : ∀ {m k n} (C : Matrix k n) (A B : Matrix m k) → (A ⊞ B) · C ≋ A · C ⊞ B · C
·-distribʳ {k = k} C A B i j = trans (sum-cong-≋ {k} (λ l → distribʳ (C l j) (A i l) (B i l))) (∑-distrib-+ {k} _ _)

·-zeroˡ : ∀ {m k n} (A : Matrix k n) → O {m} {k} · A ≋ O
·-zeroˡ {k = k} A i j = trans (sum-cong-≋ {k} (λ l → zeroˡ _)) (sum-zero k)

semiring : ℕ → Semiring c ℓ
semiring n = record
  { Carrier = Matrix n n
  ; _≈_ = _≋_
  ; _+_ = _⊞_
  ; _*_ = _·_
  ; 0# = O
  ; 1# = I
  ; isSemiring = record
    { isSemiringWithoutAnnihilatingZero = record
      { +-isCommutativeMonoid = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = ≋-refl ; sym = ≋-sym ; trans = ≋-trans }
              ; ∙-cong = λ e f i j → +-cong (e i j) (f i j) }
            ; assoc = λ A B C i j → +-assoc (A i j) (B i j) (C i j) }
          ; identity = (λ A i j → +-identityˡ (A i j)) , (λ A i j → +-identityʳ (A i j)) }
        ; comm = λ A B i j → +-comm (A i j) (B i j) }
      ; *-cong = ·-cong
      ; *-assoc = ·-assoc
      ; *-identity = ·-identityˡ , ·-identityʳ
      ; distrib = ·-distribˡ , ·-distribʳ }
    ; zero = ·-zeroˡ , ·-zeroʳ } }
