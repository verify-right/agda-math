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
-- any power of p; v may be kept fixed, because f′(a + h) ≡ f′(a) mod π
-- (`unit-step`, from Taylor's formula for D^[1] f); `hensel` iterates.
-- Lifts are unique: two roots modulo π·q that agree modulo q agree modulo
-- π·q (`unique-step`).
-- Reference: Neukirch, Algebraic Number Theory, Ch. II, Lemma 4.6
-- (Hensel's lemma); Lang, Algebra, Ch. XII, §7. Related: Mathlib
-- `hensels_lemma` (p-adic integers; classical analytic statement).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.HenselStep {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Level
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

  -- Uniqueness of lifts: if a and a + q·d (q = π·q′) are both roots modulo
  -- π·q and v inverts f′(a) modulo π, then q·d is divisible by π·q, so the
  -- two roots agree modulo π·q.
  unique-step : ∀ π q′ d v w s s′ → let q = π * q′ in
    eval f a ≈ (π * q) * s → eval f (q * d + a) ≈ (π * q) * s′ → derivative * v ≈ 1# + π * w →
    q * d ≈ (π * q) * (v * (s′ - s) - q′ * (d * d * (v * tail (q * d))) - d * w)
  unique-step π q′ d v w s s′ root root′ unit = begin
    h
      ≈⟨ solve 3 (λ h π w → h := h :* (con (ℤ.+ 1) :+ π :* w) :- h :* (π :* w)) refl h π w ⟩
    h * (1# + π * w) - h * (π * w)
      ≈⟨ +-congʳ (*-congˡ (sym unit)) ⟩
    h * (derivative * v) - h * (π * w)
      ≈⟨ solve 6 (λ h d v A E π′ → h :* (d :* v) :- π′
                    := v :* ((A :+ h :* (d :+ h :* E)) :- A) :- v :* (h :* h) :* E :- π′) refl h derivative v (eval f a) E (h * (π * w)) ⟩
    v * ((eval f a + h * (derivative + h * E)) - eval f a) - v * (h * h) * E - h * (π * w)
      ≈⟨ +-congʳ (+-congʳ (*-congˡ (+-cong (trans (sym (expansion h)) root′) (-‿cong root)))) ⟩
    v * ((π * q) * s′ - (π * q) * s) - v * (h * h) * E - h * (π * w)
      ≈⟨ solve 8 (λ π q′ d v w s s′ e →
             v :* ((π :* (π :* q′)) :* s′ :- (π :* (π :* q′)) :* s) :- v :* ((π :* q′ :* d) :* (π :* q′ :* d)) :* e :- (π :* q′ :* d) :* (π :* w)
             := (π :* (π :* q′)) :* (v :* (s′ :- s) :- q′ :* (d :* d :* (v :* e)) :- d :* w))
           refl π q′ d v w s s′ E ⟩
    (π * q) * (v * (s′ - s) - q′ * (d * d * (v * E)) - d * w) ∎
    where
    q = π * q′
    h = q * d
    E = tail h

  -- Newton's quadratic step: if v inverts f′(a) modulo q, the root modulo
  -- q becomes a root modulo q² (the case π = q, q′ = 1 of `lift`).
  newton : ∀ q t v w → eval f a ≈ q * t → derivative * v ≈ 1# + q * w →
    eval f (step q q 1# t v w + a) ≈ (q * q) * witness q q 1# t v w
  newton q t v w = lift q q 1# t v w (sym (*-identityʳ q))

------------------------------------------------------------------------
-- Iteration with a fixed approximate inverse v.

-- πᵏ.
pow : Carrier → ℕ → Carrier
pow π zero = 1#
pow π (suc k) = π * pow π k

module _ {n} (f : Vec Carrier (suc (suc n))) where

  -- f′(a + h) = f′(a) + h·T(a, h), Taylor's formula for D^[1] f.
  derivative-tail : Carrier → Carrier → Carrier
  derivative-tail a h = eval (tabulate (λ (i : Fin (suc n)) →
    eval (H.hasse (suc (Data.Fin.Base.toℕ i)) (H.hasse 1 f)) a)) h
    where import Data.Fin.Base

  derivative-expansion : ∀ a h → derivative f (h + a) ≈ derivative f a + h * derivative-tail a h
  derivative-expansion a h = sym (H.taylor a (H.hasse 1 f) h)

  -- After a step of size h = −(π·q′·t·v), v still inverts f′ modulo π.
  unit-step : ∀ π q′ t v w a → derivative f a * v ≈ 1# + π * w →
    derivative f (step f a π (π * q′) q′ t v w + a) * v
      ≈ 1# + π * (w - q′ * (t * (v * (v * derivative-tail a (step f a π (π * q′) q′ t v w)))))
  unit-step π q′ t v w a unit = begin
    derivative f (h + a) * v ≈⟨ *-cong (derivative-expansion a h) refl ⟩
    (derivative f a + h * T) * v
      ≈⟨ solve 7 (λ d q′ π t v w e → (d :+ (:- (π :* q′ :* t :* v)) :* e) :* v
                  := d :* v :- π :* (q′ :* (t :* (v :* (v :* e))))) refl
           (derivative f a) q′ π t v w T ⟩
    derivative f a * v - π * (q′ * (t * (v * (v * T)))) ≈⟨ +-cong unit refl ⟩
    1# + π * w - π * (q′ * (t * (v * (v * T))))
      ≈⟨ solve 4 (λ π w x _ → con (ℤ.+ 1) :+ π :* w :- π :* x := con (ℤ.+ 1) :+ π :* (w :- x)) refl
           π w (q′ * (t * (v * (v * T)))) π ⟩
    1# + π * (w - q′ * (t * (v * (v * T)))) ∎
    where
    h = step f a π (π * q′) q′ t v w
    T = derivative-tail a h

  -- A root modulo πᵏ⁺¹ with f′(a)·v ≡ 1 (mod π) lifts to a root modulo
  -- π^(m+k+1), keeping v (`hensel`).
  record Lifted (π v : Carrier) (e : ℕ) : Set (c Level.⊔ ℓ) where
    field
      point residual unit-error : Carrier
      is-root : eval f point ≈ pow π e * residual
      is-unit : derivative f point * v ≈ 1# + π * unit-error

  hensel : ∀ π v m k → Lifted π v (suc k) → Lifted π v (suc (m ℕ.+ k))
  hensel π v zero k L = L
  hensel π v (suc m) k L = record
    { point = step f a π (pow π (suc k′)) (pow π k′) t v w + a
    ; residual = witness f a π (pow π (suc k′)) (pow π k′) t v w
    ; unit-error = w - pow π k′ * (t * (v * (v * derivative-tail a (step f a π (pow π (suc k′)) (pow π k′) t v w))))
    ; is-root = lift f a π (pow π (suc k′)) (pow π k′) t v w refl is-root is-unit
    ; is-unit = unit-step π (pow π k′) t v w a is-unit }
    where
    k′ = m ℕ.+ k
    open Lifted (hensel π v m k L) renaming (point to a; residual to t; unit-error to w)
