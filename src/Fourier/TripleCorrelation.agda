{-# OPTIONS --safe --without-K #-}
-- The BLR triple correlation in Fourier form.
--
-- For a binary operation ∘ on Fin n, a multiplicative kernel K
-- (K(k, x ∘ y) = K(k, x)·K(k, y)) and a backward kernel L forming an
-- orthogonal pair with K of size s (Σ_k L(x, k)K(k, y) = s·[x = y]),
--   s · Σ_{x,y} f(x)·g(y)·h(x ∘ y) = Σ_k T f(k)·T g(k)·Ľ h(k)   (`triple`),
-- where T f(k) = Σ_x K(k, x) f(x) and Ľ h(k) = Σ_z L(z, k) h(z).
-- Proof: the left sum is ⟨h, f * g⟩ (`triple-convolution`); invert f * g
-- and apply Plancherel (`plancherel`) and the convolution theorem. With f = g = h = (−1)^F on 𝔽₂ⁿ and
-- the Walsh characters (L = K, s = 2ⁿ) this is the identity behind the
-- Blum–Luby–Rubinfeld linearity test: Pr[F(x)+F(y) = F(x+y)] = ½ + ½Σ F̂³.
-- References: M. Blum, M. Luby, R. Rubinfeld, Self-testing/correcting with
-- applications to numerical problems, JCSS 47 (1993); R. O'Donnell,
-- Analysis of Boolean Functions (2014), Theorem 1.30. Lean counterpart:
-- tcslib, TCSlib/BooleanAnalysis/BLR.lean.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.TripleCorrelation (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin)
open import Algebra.FiniteSums R
open import Relation.Binary.Reasoning.Setoid setoid
open import Fourier.Convolution R using (convolution; convolution-hom)
open import Fourier.Inversion R using (transform; OrthogonalPair; unnormalized-inversion)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

module _ {n} (op : Fin n → Fin n → Fin n) where

  -- Σ_z h(z)·(f * g)(z) = Σ_{x,y} f(x)·g(y)·h(x ∘ y).
  triple-convolution : ∀ (f g h : Fin n → Carrier) →
    sum n (λ z → h z * convolution op f g z) ≈ sum n (λ x → sum n (λ y → f x * g y * h (op x y)))
  triple-convolution f g h = begin
    sum n (λ z → h z * sum n (λ x → sum n (λ y → delta z (op x y) * (f x * g y))))
      ≈⟨ sum-cong n _ _ (λ z → sym (sum-mulˡ n (h z) _)) ⟩
    sum n (λ z → sum n (λ x → h z * sum n (λ y → delta z (op x y) * (f x * g y))))
      ≈⟨ sum-swap n n _ ⟩
    sum n (λ x → sum n (λ z → h z * sum n (λ y → delta z (op x y) * (f x * g y))))
      ≈⟨ sum-cong n _ _ (λ x → trans (sum-cong n _ _ (λ z → sym (sum-mulˡ n (h z) _))) (sum-swap n n _)) ⟩
    sum n (λ x → sum n (λ y → sum n (λ z → h z * (delta z (op x y) * (f x * g y)))))
      ≈⟨ sum-cong n _ _ (λ x → sum-cong n _ _ (λ y → pick x y)) ⟩
    sum n (λ x → sum n (λ y → f x * g y * h (op x y))) ∎
    where
    pick : ∀ x y → sum n (λ z → h z * (delta z (op x y) * (f x * g y))) ≈ f x * g y * h (op x y)
    pick x y = begin
      sum n (λ z → h z * (delta z (op x y) * (f x * g y)))
        ≈⟨ sum-cong n _ _ (λ z → trans (solve 3 (λ a d c → a :* (d :* c) := (d :* a) :* c) refl (h z) _ _)
             (*-congʳ (*-congʳ (delta-sym z (op x y))))) ⟩
      sum n (λ z → delta (op x y) z * h z * (f x * g y))
        ≈⟨ sum-mulʳ n (f x * g y) (λ z → delta (op x y) z * h z) ⟩
      sum n (λ z → delta (op x y) z * h z) * (f x * g y)
        ≈⟨ *-congʳ (select n (op x y) h) ⟩
      h (op x y) * (f x * g y)
        ≈⟨ solve 3 (λ a b c → c :* (a :* b) := a :* b :* c) refl (f x) (g y) (h (op x y)) ⟩
      f x * g y * h (op x y) ∎

  module _ (K L : Fin n → Fin n → Carrier) {s : Carrier}
    (character : ∀ k x y → K k (op x y) ≈ K k x * K k y)
    (O : OrthogonalPair n s K L) where

    Ľ : (Fin n → Carrier) → Fin n → Carrier
    Ľ h k = sum n (λ z → L z k * h z)

    -- Plancherel: s·Σ_z h(z)·u(z) = Σ_k T u(k)·Ľ h(k).
    plancherel : ∀ (u h : Fin n → Carrier) →
      s * sum n (λ z → h z * u z) ≈ sum n (λ k → transform K u k * sum n (λ z → L z k * h z))
    plancherel u h = begin
      s * sum n (λ z → h z * u z)
        ≈⟨ trans (sym (sum-mulˡ n s _)) (sum-cong n _ _ (λ z →
             trans (solve 3 (λ a b d → a :* (b :* d) := b :* (a :* d)) refl s (h z) (u z))
                   (*-congˡ (sym (unnormalized-inversion O u z))))) ⟩
      sum n (λ z → h z * sum n (λ k → L z k * transform K u k))
        ≈⟨ sum-cong n _ _ (λ z → trans (sym (sum-mulˡ n (h z) _)) (sum-cong n _ _ (λ k →
             solve 3 (λ a b t → a :* (b :* t) := t :* (b :* a)) refl (h z) (L z k) _))) ⟩
      sum n (λ z → sum n (λ k → transform K u k * (L z k * h z)))
        ≈⟨ trans (sum-swap n n _) (sum-cong n _ _ (λ k → sum-mulˡ n _ _)) ⟩
      sum n (λ k → transform K u k * sum n (λ z → L z k * h z)) ∎

    triple : ∀ (f g h : Fin n → Carrier) →
      s * sum n (λ x → sum n (λ y → f x * g y * h (op x y)))
        ≈ sum n (λ k → transform K f k * transform K g k * sum n (λ z → L z k * h z))
    triple f g h = trans (*-congˡ (sym (triple-convolution f g h)))
      (trans (plancherel (convolution op f g) h)
        (sum-cong n _ _ (λ k → *-congʳ (convolution-hom op K character f g k))))

    -- If L is also multiplicative in its first argument, the additive energy
    -- (Gowers U² sum) Σ_z (f * g)(z)·(u * v)(z) = Σ_{x∘y = x'∘y'} f g u v
    -- has transform s·Σ_z (f*g)(u*v) = Σ_k T f·T g·Ľ u·Ľ v      (`energy`).
    -- For ±1 characters on 𝔽₂ⁿ: ‖f‖⁴_{U²} = Σ f̂⁴ (O'Donnell, §1.6).
    energy : (∀ k x y → L (op x y) k ≈ L x k * L y k) → ∀ (f g u v : Fin n → Carrier) →
      s * sum n (λ z → convolution op u v z * convolution op f g z)
        ≈ sum n (λ k → transform K f k * transform K g k * (Ľ u k * Ľ v k))
    energy characterL f g u v = trans (plancherel (convolution op f g) (convolution op u v))
      (sum-cong n _ _ (λ k → *-cong (convolution-hom op K character f g k)
        (convolution-hom op (λ k z → L z k) characterL u v k)))
