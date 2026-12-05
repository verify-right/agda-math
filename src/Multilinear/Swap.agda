{-# OPTIONS --safe --without-K #-}
-- Swapping two variables of a multilinear polynomial.
--
-- In variables xᵢ, xⱼ (others fixed), a multilinear f is
--   f = A + B·xᵢ + C·xⱼ + D·xᵢxⱼ                              (`f`),
-- with ∂ᵢf = B + D·xⱼ, ∂ⱼf = C + D·xᵢ and ∂ᵢ∂ⱼf = D. For the swap τ and
-- h = xᵢ − xⱼ (`swap`):
--   f(x) − f(τx) = h·(∂ᵢf(x) − ∂ⱼf(x)) + h²·∂ᵢ∂ⱼf(x),
-- in every commutative ring. Used for exchange couplings on slices
-- (Sambale and Sinulis, arXiv:2010.16289, §3).
open import Algebra.Bundles using (CommutativeRing)
module Multilinear.Swap {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_)

f : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
f A B C D xi xj = A + B * xi + C * xj + D * xi * xj

∂ᵢ ∂ⱼ : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
∂ᵢ A B C D xi xj = B + D * xj
∂ⱼ A B C D xi xj = C + D * xi

swap : ∀ A B C D xi xj →
  f A B C D xi xj - f A B C D xj xi
    ≈ (xi - xj) * (∂ᵢ A B C D xi xj - ∂ⱼ A B C D xi xj) + (xi - xj) * (xi - xj) * D
swap = solve 6 (λ A B C D xi xj →
  (A :+ B :* xi :+ C :* xj :+ D :* xi :* xj) :- (A :+ B :* xj :+ C :* xi :+ D :* xj :* xi)
    := (xi :- xj) :* ((B :+ D :* xj) :- (C :+ D :* xi)) :+ (xi :- xj) :* (xi :- xj) :* D) refl
