{-# OPTIONS --safe --without-K #-}
-- Fourier expansion of an m-fold convolution on a finite abelian group.
--
-- For f₁, …, f_m : G → R, `iterated (f₁ ∷ ⋯ ∷ f_m) z` is
--   Σ_{x₁ ∙ ⋯ ∙ x_m = z} f₁(x₁)⋯f_m(x_m).
-- With fᵢ the uniform weight on a block Pᵢ ⊆ G this is the probability that
-- one independent uniform choice per block sums to z (`conditionalSumMass`
-- of the source).
--
-- `iterated-transform`: for a multiplicative kernel K with K(k, e) = 1, the
-- transform of the m-fold convolution is the product of the transforms
-- (iterate `Fourier.GroupConvolution.On.convolution-transform`).
-- `iterated-fourier`: with an orthogonal pair (K, L) of size s and
-- inv·s = 1 (`Fourier.Inversion.normalized-inversion`),
--   iterated fs z = inv · Σ_k L(z, k) Π_i (K fᵢ)(k).
-- For G = ℤ/p, K(k, x) = e(kx), L(z, k) = e(−kz), s = p this is
-- conditional_sum_mass_fourier_eq of lean4-graham-rearrangement-conjecture,
-- GrahamRearrangement/BooleanSlice/Fourier.lean (constructive counterpart:
-- any commutative ring with the required characters, no ℂ).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Fourier.IteratedConvolution (R : CommutativeRing 0ℓ 0ℓ) {n : ℕ} (G : Group n) where

open CommutativeRing R
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; foldr′)
open import Algebra.FiniteSums R using (sum; sum-cong; delta; select; delta-sym)
open import Fourier.Inversion R using (transform; OrthogonalPair; normalized-inversion)
open import Fourier.GroupConvolution R using (module On)
open On G using (difference; convolution-transform)
open Group G using (e)

-- Point mass at the identity; the empty convolution.
point : Fin n → Carrier
point = delta e

iterated : ∀ {m} → Vec (Fin n → Carrier) m → Fin n → Carrier
iterated []       = point
iterated (f ∷ fs) = difference f (iterated fs)

product : ∀ {m} → Vec Carrier m → Carrier
product = foldr′ _*_ 1#

module _ (K : Fin n → Fin n → Carrier)
         (multiplicative : ∀ k x y → K k (Group._∙_ G x y) ≈ K k x * K k y)
         (unit : ∀ k → K k e ≈ 1#) where

  transform-point : ∀ k → transform K point k ≈ 1#
  transform-point k = trans (sum-cong n _ _ (λ x → *-comm (K k x) (delta e x))) (trans (select n e (K k)) (unit k))

  iterated-transform : ∀ {m} (fs : Vec (Fin n → Carrier) m) k →
    transform K (iterated fs) k ≈ product (map (λ f → transform K f k) fs)
  iterated-transform [] k = transform-point k
  iterated-transform (f ∷ fs) k =
    trans (convolution-transform K multiplicative f (iterated fs) k) (*-congˡ (iterated-transform fs k))

  iterated-fourier : ∀ {size inv} {L : Fin n → Fin n → Carrier} → OrthogonalPair n size K L →
    inv * size ≈ 1# → ∀ {m} (fs : Vec (Fin n → Carrier) m) z →
    iterated fs z ≈ inv * transform L (λ k → product (map (λ f → transform K f k) fs)) z
  iterated-fourier {L = L} O inverse fs z = trans (sym (normalized-inversion O inverse (iterated fs) z))
    (*-congˡ (sum-cong n _ _ (λ k → *-congˡ (iterated-transform fs k))))
