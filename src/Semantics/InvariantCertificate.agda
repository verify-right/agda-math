{-# OPTIONS --safe --without-K #-}
-- Algebraic certificates for polynomial invariants over 𝔽_q.
--
-- For a system of `Semantics.PolynomialInvariant` (update T, invariant
-- polynomials I₁, …, I_s, safety polynomial P), the two implications of
-- inductive invariance are polynomial consequence problems:
--   (preserve r) Iᵣ∘T vanishes on the common zeros of I   (`successor r`),
--   (safe)       P vanishes on the common zeros of I.
-- `certify` decides each by `Certificate.FiniteNullstellensatz.decide`:
-- either a coefficient-level identity
--   Iᵣ∘T ≈ Σᵢ Aᵢ·Iᵢ + Σ b·x^α·(Xⱼ^q − Xⱼ),   P ≈ Σᵢ Aᵢ·Iᵢ + Σ …,
-- or a counterexample state. Together with the initial check, the
-- certificates yield `PolynomialInvariant.System.Verified` (`verified`),
-- hence safety of all reachable states.
-- The identities are independent of the state enumeration that produced
-- them; checking them needs coefficient arithmetic only.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Data.List.Base
module Semantics.InvariantCertificate {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (frobenius : ∀ x → Data.List.Base.foldr _⊗_ 𝟙 (Data.List.Base.replicate q x) ≡ x)
  where

open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (trans; sym)
open import Certificate.Macaulay isField using (SPoly; evalS)
open import Certificate.FiniteNullstellensatz isField inverse 1≢0 frobenius as N using (Certificate; decide; sound)
open import Semantics.PolynomialInvariant isField inverse using (module System)

module Certified {k s} (T : Fin k → SPoly k) (x₀ : Vec (Fin q) k) (I : Fin s → SPoly k) (P : SPoly k) where
  open System T x₀ I P

  record Certificates : Set where
    field
      init : Inv x₀
      preserve : ∀ r → Certificate I (successor r)
      safe : Certificate I P

  verified : Certificates → Verified
  verified c = record
    { init = Certificates.init c
    ; preserve = λ x i r → trans (sym (successor-eval r x)) (sound I (successor r) (Certificates.preserve c r) x i)
    ; safe = λ x i → sound I P (Certificates.safe c) x i
    }

  -- Each obligation: a certificate or a counterexample state.
  certify-preserve : ∀ r → Σ (Vec (Fin q) k) (N.Counterexample′ I (successor r)) ⊎ Certificate I (successor r)
  certify-preserve r = decide I (successor r)

  certify-safe : Σ (Vec (Fin q) k) (N.Counterexample′ I P) ⊎ Certificate I P
  certify-safe = decide I P
