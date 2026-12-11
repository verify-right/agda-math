{-# OPTIONS --safe --without-K #-}
-- One Hensel (Newton) step with explicit witnesses, over any commutative ring.
--
-- Let f be a polynomial (coefficient vector), a a point and π, q, q′ ring
-- elements with q = π·q′ (think q = πᵏ, k ≥ 1). Write f′(a) for the first
-- Hasse derivative D^[1]f evaluated at a (`derivative`). Suppose
--   f(a) = q·t            (a is a root modulo q),
--   f′(a)·v = 1 + π·w     (v inverts f′(a) modulo π).
-- Then for h = −(q·t·v),
--   f(a + h) = (π·q)·(−t·w + q′·t²·v²·E)                    (`lift`),
-- where E is the value at h of the Taylor tail Σ_{i≥2} D^[i]f(a)·h^(i−2).
-- So a + h is a root modulo π·q = π^(k+1), and a + h ≡ a modulo q.
-- Proof: Taylor's formula f(a + h) = f(a) + h·(f′(a) + h·E)
-- (`Polynomial.Hasse.taylor`) and ring arithmetic.
-- With π = q, q′ = 1 the root modulo q becomes a root modulo q² (`newton`).
-- Instances: ℤ with π = p (Hensel's lemma for simple roots), Galois rings
-- GR(pᵉ, r) with π = p. Iterating the step lifts a simple root modulo p to
-- any power of p; v may be kept fixed, because f′(a + h) ≡ f′(a) mod π.
-- Reference: Neukirch, Algebraic Number Theory, Ch. II, Lemma 4.6
-- (Hensel's lemma); Lang, Algebra, Ch. XII, §7. Related: Mathlib
-- `hensels_lemma` (p-adic integers; classical analytic statement).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.HenselStep {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; tabulate; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Vector semiring using (eval)
import Polynomial.Hasse commutativeSemiring as H
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
import Data.Integer.Base as ℤ

module _ {n} (f : Vec Carrier (suc (suc n))) (a : Carrier) where

  -- f′(a) = (D^[1] f)(a).
  derivative : Carrier
  derivative = eval (H.hasse 1 f) a

  -- E(h) = Σ_{i≥2} (D^[i] f)(a)·h^(i−2).
  tail : Carrier → Carrier
  tail h = eval (tabulate (λ (i : Fin n) → eval (H.hasse (suc (suc (Data.Fin.Base.toℕ i))) f) a)) h
    where import Data.Fin.Base

  expansion : ∀ h → eval f (h + a) ≈ eval f a + h * (derivative + h * tail h)
  expansion h = sym (H.taylor a f h)

  module _ (π q q′ t v w : Carrier) where

    step : Carrier
    step = - (q * t * v)

    witness : Carrier
    witness = - (t * w) + q′ * (t * t * (v * v * tail step))

    lift : q ≈ π * q′ → eval f a ≈ q * t → derivative * v ≈ 1# + π * w →
      eval f (step + a) ≈ (π * q) * witness
    lift q≈ root unit = begin
      eval f (step + a) ≈⟨ expansion step ⟩
      eval f a + step * (derivative + step * E) ≈⟨ +-cong root refl ⟩
      q * t + step * (derivative + step * E)
        ≈⟨ solve 5 (λ q t v d e → q :* t :+ (:- (q :* t :* v)) :* (d :+ (:- (q :* t :* v)) :* e)
                     := q :* t :- q :* t :* (d :* v) :+ q :* q :* (t :* t :* (v :* v :* e))) refl q t v derivative E ⟩
      q * t - q * t * (derivative * v) + q * q * (t * t * (v * v * E))
        ≈⟨ +-cong (+-cong refl (-‿cong (*-cong refl unit))) (*-cong (*-cong q≈ refl) refl) ⟩
      q * t - q * t * (1# + π * w) + π * q′ * q * (t * t * (v * v * E))
        ≈⟨ solve 7 (λ q t w π q′ v e → q :* t :- q :* t :* (con (ℤ.+ 1) :+ π :* w) :+ π :* q′ :* q :* (t :* t :* (v :* v :* e))
                     := (π :* q) :* ((:- (t :* w)) :+ q′ :* (t :* t :* (v :* v :* e)))) refl q t w π q′ v E ⟩
      (π * q) * witness ∎
      where E = tail step

  -- Newton's quadratic step: if v inverts f′(a) modulo q, the root modulo
  -- q becomes a root modulo q² (the case π = q, q′ = 1 of `lift`).
  newton : ∀ q t v w → eval f a ≈ q * t → derivative * v ≈ 1# + q * w →
    eval f (step q q 1# t v w + a) ≈ (q * q) * witness q q 1# t v w
  newton q t v w = lift q q 1# t v w (sym (*-identityʳ q))
