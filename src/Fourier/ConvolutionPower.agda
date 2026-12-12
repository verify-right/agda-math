{-# OPTIONS --safe --without-K #-}
-- Fourier transforms of convolution powers.
--
-- For any binary operation on Fin n and any kernel K with
-- K(k, x ∘ y) = K(k, x)·K(k, y), the m-fold convolution power of f
-- (f, f * f, f * (f * f), …; `power`) has transform
--   T(f^{*m})(k) = (T f (k))ᵐ                                  (`power-transform`),
-- by induction from `Fourier.Convolution.convolution-hom`. For the
-- characters of a finite abelian group this is the law of the sum of m
-- independent copies of a random variable in Fourier form.
-- Reference: A. Terras, Fourier Analysis on Finite Groups and
-- Applications, Cambridge University Press (1999) (convolution theorem).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.ConvolutionPower (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Fourier.Convolution R using (convolution; convolution-hom)
import Fourier.Inversion R as FT

module _ {n} (op : Fin n → Fin n → Fin n) (K : Fin n → Fin n → Carrier)
  (character : ∀ k x y → K k (op x y) ≈ K k x * K k y) where

  -- power m f = f^{*(m+1)}.
  power : ℕ → (Fin n → Carrier) → Fin n → Carrier
  power zero f = f
  power (suc m) f = convolution op f (power m f)

  -- xᵐ⁺¹.
  pow : ℕ → Carrier → Carrier
  pow zero x = x
  pow (suc m) x = x * pow m x

  power-transform : ∀ m f k → FT.transform K (power m f) k ≈ pow m (FT.transform K f k)
  power-transform zero f k = refl
  power-transform (suc m) f k =
    trans (convolution-hom op K character f (power m f) k) (*-congˡ (power-transform m f k))
