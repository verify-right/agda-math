{-# OPTIONS --safe --without-K #-}
-- Strassen's algorithm: a 2 × 2 matrix product with seven multiplications.
--
-- For A = [[a₁₁, a₁₂], [a₂₁, a₂₂]] and B likewise, with
--   m₁ = (a₁₁ + a₂₂)(b₁₁ + b₂₂),  m₂ = (a₂₁ + a₂₂) b₁₁,
--   m₃ = a₁₁ (b₁₂ − b₂₂),          m₄ = a₂₂ (b₂₁ − b₁₁),
--   m₅ = (a₁₁ + a₁₂) b₂₂,          m₆ = (a₂₁ − a₁₁)(b₁₁ + b₁₂),
--   m₇ = (a₁₂ − a₂₂)(b₂₁ + b₂₂),
-- the product AB is [[m₁ + m₄ − m₅ + m₇, m₃ + m₅], [m₂ + m₄, m₁ − m₂ + m₃ + m₆]]
-- (`strassen`). Hence the 2 × 2 matrix multiplication tensor has rank ≤ 7.
-- Over a commutative ring, as in the source. The identity also holds over
-- noncommutative rings (no step swaps factors), which is what the
-- recursive O(n^log₂7) algorithm uses; that version is not proved here.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/LinearAlgebra/Matrix/BilinearTensor/Strassen.lean,
--   `PaperLib.Matrix.strassenMul`, `strassenMul_eq_mul` (direct port).
-- Reference: V. Strassen, "Gaussian elimination is not optimal",
-- Numer. Math. 13 (1969), 354–356.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Strassen {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_)

-- A 2 × 2 matrix as its entries in row-major order.
record M₂ : Set c where
  constructor [_,_,_,_]
  field
    e₁₁ e₁₂ e₂₁ e₂₂ : Carrier

open M₂

_·_ : M₂ → M₂ → M₂
A · B = [ e₁₁ A * e₁₁ B + e₁₂ A * e₂₁ B , e₁₁ A * e₁₂ B + e₁₂ A * e₂₂ B
        , e₂₁ A * e₁₁ B + e₂₂ A * e₂₁ B , e₂₁ A * e₁₂ B + e₂₂ A * e₂₂ B ]

strassenMul : M₂ → M₂ → M₂
strassenMul [ a₁₁ , a₁₂ , a₂₁ , a₂₂ ] [ b₁₁ , b₁₂ , b₂₁ , b₂₂ ] =
  [ m₁ + m₄ - m₅ + m₇ , m₃ + m₅ , m₂ + m₄ , m₁ - m₂ + m₃ + m₆ ]
  where
  m₁ = (a₁₁ + a₂₂) * (b₁₁ + b₂₂)
  m₂ = (a₂₁ + a₂₂) * b₁₁
  m₃ = a₁₁ * (b₁₂ - b₂₂)
  m₄ = a₂₂ * (b₂₁ - b₁₁)
  m₅ = (a₁₁ + a₁₂) * b₂₂
  m₆ = (a₂₁ - a₁₁) * (b₁₁ + b₁₂)
  m₇ = (a₁₂ - a₂₂) * (b₂₁ + b₂₂)

-- Entrywise equality.
_≋_ : M₂ → M₂ → Set ℓ
A ≋ B = (e₁₁ A ≈ e₁₁ B × e₁₂ A ≈ e₁₂ B) × (e₂₁ A ≈ e₂₁ B × e₂₂ A ≈ e₂₂ B)

strassen : ∀ A B → strassenMul A B ≋ (A · B)
strassen [ a₁₁ , a₁₂ , a₂₁ , a₂₂ ] [ b₁₁ , b₁₂ , b₂₁ , b₂₂ ] =
  (top-left a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ , top-right a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂)
  , (bottom-left a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ , bottom-right a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂)
  where
  top-left = solve 8 (λ a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ →
    (a₁₁ :+ a₂₂) :* (b₁₁ :+ b₂₂) :+ a₂₂ :* (b₂₁ :- b₁₁) :- (a₁₁ :+ a₁₂) :* b₂₂ :+ (a₁₂ :- a₂₂) :* (b₂₁ :+ b₂₂)
      := a₁₁ :* b₁₁ :+ a₁₂ :* b₂₁) refl
  top-right = solve 8 (λ a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ →
    a₁₁ :* (b₁₂ :- b₂₂) :+ (a₁₁ :+ a₁₂) :* b₂₂ := a₁₁ :* b₁₂ :+ a₁₂ :* b₂₂) refl
  bottom-left = solve 8 (λ a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ →
    (a₂₁ :+ a₂₂) :* b₁₁ :+ a₂₂ :* (b₂₁ :- b₁₁) := a₂₁ :* b₁₁ :+ a₂₂ :* b₂₁) refl
  bottom-right = solve 8 (λ a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ →
    (a₁₁ :+ a₂₂) :* (b₁₁ :+ b₂₂) :- (a₂₁ :+ a₂₂) :* b₁₁ :+ a₁₁ :* (b₁₂ :- b₂₂) :+ (a₂₁ :- a₁₁) :* (b₁₁ :+ b₁₂)
      := a₂₁ :* b₁₂ :+ a₂₂ :* b₂₂) refl
