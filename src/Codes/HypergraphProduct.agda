{-# OPTIONS --safe --without-K #-}
-- The hypergraph product of two check matrices satisfies the CSS condition.
--
-- For check matrices H₁ (m₁ × n₁) and H₂ (m₂ × n₂) over a commutative
-- semiring, the hypergraph product code has n₁n₂ + m₁m₂ qubits and checks
--   H_X = [ H₁ ⊗ I | I ⊗ H₂ᵀ ],      H_Z = [ I ⊗ H₂ | H₁ᵀ ⊗ I ].
-- By the Kronecker mixed-product rule both blocks of H_X·H_Zᵀ equal H₁ ⊗ H₂ᵀ:
--   H_X · H_Zᵀ = H₁ ⊗ H₂ᵀ + H₁ ⊗ H₂ᵀ                         (`css-product`),
-- so H_X · H_Zᵀ = 0 whenever x + x = 0, as over 𝔽₂ (`css`). That is the
-- condition for H_X and H_Z to define a CSS code.
-- Block rule: [X | Y]·[U | V]ᵀ = X·Uᵀ + Y·Vᵀ (`hcat-product`).
-- Reference: J.-P. Tillich and G. Zémor, "Quantum LDPC codes with positive
-- rate and minimum distance proportional to the square root of the
-- blocklength", IEEE Trans. Inform. Theory 60 (2014), 1193–1202.
open import Algebra.Bundles using (CommutativeSemiring)
module Codes.HypergraphProduct {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using ([_,_]′)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Kronecker R

-- [X | Y].
hcat : ∀ {m a b} → Matrix m a → Matrix m b → Matrix m (a ℕ.+ b)
hcat {a = a} X Y i j = [ X i , Y i ]′ (splitAt a j)

infixl 6 _⊞_
_⊞_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(A ⊞ B) i j = A i j + B i j

private
  left : ∀ {m a b} (X : Matrix m a) (Y : Matrix m b) i j → hcat X Y i (j ↑ˡ b) ≈ X i j
  left {a = a} {b} X Y i j = reflexive (P.cong [ X i , Y i ]′ (splitAt-↑ˡ a j b))

  right : ∀ {m a b} (X : Matrix m a) (Y : Matrix m b) i j → hcat X Y i (a ↑ʳ j) ≈ Y i j
  right {a = a} {b} X Y i j = reflexive (P.cong [ X i , Y i ]′ (splitAt-↑ʳ a b j))

hcat-product : ∀ {m p a b} (X : Matrix m a) (Y : Matrix m b) (U : Matrix p a) (V : Matrix p b) →
  hcat X Y · (hcat U V) ᵀ ≋ X · U ᵀ ⊞ Y · V ᵀ
hcat-product {a = a} {b} X Y U V i k = trans (sum-↑ a _)
  (+-cong (sum-cong-≋ {a} (λ j → *-cong (left X Y i j) (left U V k j)))
          (sum-cong-≋ {b} (λ j → *-cong (right X Y i j) (right U V k j))))

I-symmetric : ∀ {n} → I {n} ᵀ ≋ I
I-symmetric zero zero = refl
I-symmetric zero (suc j) = refl
I-symmetric (suc i) zero = refl
I-symmetric (suc i) (suc j) = I-symmetric i j

module _ {m₁ n₁ m₂ n₂} (H₁ : Matrix m₁ n₁) (H₂ : Matrix m₂ n₂) where

  H-X : Matrix (m₁ ℕ.* n₂) (n₁ ℕ.* n₂ ℕ.+ m₁ ℕ.* m₂)
  H-X = hcat (H₁ ⊗ I {n₂}) (I {m₁} ⊗ H₂ ᵀ)

  H-Z : Matrix (n₁ ℕ.* m₂) (n₁ ℕ.* n₂ ℕ.+ m₁ ℕ.* m₂)
  H-Z = hcat (I {n₁} ⊗ H₂) (H₁ ᵀ ⊗ I {m₂})

  private
    first : (H₁ ⊗ I {n₂}) · (I {n₁} ⊗ H₂) ᵀ ≋ H₁ ⊗ H₂ ᵀ
    first = ≋-trans (·-cong {A = H₁ ⊗ I {n₂}} ≋-refl (transpose (I {n₁}) H₂))
      (≋-trans (mixed-product H₁ (I {n₂}) (I {n₁} ᵀ) (H₂ ᵀ))
        (⊗-cong (≋-trans (·-cong {A = H₁} ≋-refl I-symmetric) (·-identityʳ H₁)) (·-identityˡ (H₂ ᵀ))))

    second : (I {m₁} ⊗ H₂ ᵀ) · (H₁ ᵀ ⊗ I {m₂}) ᵀ ≋ H₁ ⊗ H₂ ᵀ
    second = ≋-trans (·-cong {A = I {m₁} ⊗ H₂ ᵀ} ≋-refl (transpose (H₁ ᵀ) (I {m₂})))
      (≋-trans (mixed-product (I {m₁}) (H₂ ᵀ) H₁ (I {m₂} ᵀ))
        (⊗-cong (·-identityˡ H₁) (≋-trans (·-cong {A = H₂ ᵀ} ≋-refl I-symmetric) (·-identityʳ (H₂ ᵀ)))))

  css-product : H-X · H-Z ᵀ ≋ H₁ ⊗ H₂ ᵀ ⊞ H₁ ⊗ H₂ ᵀ
  css-product i k = trans (hcat-product {a = n₁ ℕ.* n₂} {b = m₁ ℕ.* m₂} (H₁ ⊗ I {n₂}) (I {m₁} ⊗ H₂ ᵀ) (I {n₁} ⊗ H₂) (H₁ ᵀ ⊗ I {m₂}) i k)
    (+-cong (first i k) (second i k))

  css : (∀ x → x + x ≈ 0#) → H-X · H-Z ᵀ ≋ O
  css char2 i k = trans (css-product i k) (char2 _)
