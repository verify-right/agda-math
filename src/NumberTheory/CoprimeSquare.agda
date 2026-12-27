{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Coprime factors of a square in ℤ
--
-- (1) `coprime-square`: if s·a + t·b = 1 and a·b = c·c, then a = d·d or
--     a = −(d·d).  If moreover a ≥ 0, then a = d·d (`coprime-square-nonneg`).
--     The sign cannot be dropped: a = b = −1, c = 1.
--     This is `Algebra.CoprimePower.coprime-power` with exponent 2, whose
--     unit η satisfies η = ±1 in ℤ.  Compare
--     `Algebra.CoprimePowerInteger.integer-coprime-odd-power` (odd exponents).
--
-- (2) `square-divides`: if z·z = h·h·k then z = h·w.  Write h = g·h₁,
--     z = g·z₁ with s·h₁ + t·z₁ = 1 (a gcd certificate).  Then
--     zz-eq = h₁²·k, so h₁ divides zz-eq and is coprime to it, hence is a unit.
--
-- Counterpart of Mathlib `Int.sq_of_gcd_eq_one` (Mathlib/RingTheory/Int/Basic.lean)
-- and of the divisibility step in `not_fermat_42` (Mathlib/NumberTheory/FLT/Four.lean),
-- mathlib4 revision 35ec9f9683d3b0b7779e3c3cad1eee404e19498b.
------------------------------------------------------------------------
module NumberTheory.CoprimeSquare where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _≤_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (gcdZ; cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime; GCD; Unit)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

-- A unit of ℤ is ±1.
unit-pm : ∀ η → Unit η → (η ≡ + 1) ⊎ (η ≡ -[1+ 0 ])
unit-pm η u = go η (NP.m*n≡1⇒m≡1 ∣ η ∣ ∣ Unit.inv u ∣ (trans (sym (ZP.abs-* η (Unit.inv u))) (cong ∣_∣ (Unit.inv-η u))))
  where
  go : ∀ η → ∣ η ∣ ≡ 1 → (η ≡ + 1) ⊎ (η ≡ -[1+ 0 ])
  go (+ .1) refl = inj₁ refl
  go -[1+ .0 ] refl = inj₂ refl

private
  pow2 : ∀ d → CP.pow d 2 ≡ d ℤ.* d
  pow2 d = cong (d ℤ.*_) (ZP.*-identityʳ d)

  neg-sq : ∀ d → d ℤ.* d ℤ.* -[1+ 0 ] ≡ ℤ.- (d ℤ.* d)
  neg-sq = solve-∀

coprime-square : ∀ {a b c} → Coprime a b → a ℤ.* b ≡ c ℤ.* c →
  (Σ ℤ λ d → a ≡ d ℤ.* d) ⊎ (Σ ℤ λ d → a ≡ ℤ.- (d ℤ.* d))
coprime-square {a} {b} {c} cop ab with CP.coprime-power (λ x → x ZP.≟ + 0) cancelZ gcdZ a b c 1 cop (trans ab (sym (pow2 c)))
... | d , η , u , eq with unit-pm η u
... | inj₁ refl = inj₁ (d , trans eq (trans (cong (ℤ._* + 1) (pow2 d)) (ZP.*-identityʳ (d ℤ.* d))))
... | inj₂ refl = inj₂ (d , trans eq (trans (cong (ℤ._* -[1+ 0 ]) (pow2 d)) (neg-sq d)))

sq-nat : ∀ d → d ℤ.* d ≡ + (∣ d ∣ ℕ.* ∣ d ∣)
sq-nat (+ n) = sym (ZP.pos-* n n)
sq-nat -[1+ n ] = refl

-- A nonnegative integer equal to −(d·d) is 0 = 0·0.
nonneg-neg-square : ∀ {a d} → + 0 ≤ a → a ≡ ℤ.- (d ℤ.* d) → a ≡ + 0 ℤ.* + 0
nonneg-neg-square {a} {d} 0≤a eq = nn a (∣ d ∣ ℕ.* ∣ d ∣) 0≤a (trans eq (cong ℤ.-_ (sq-nat d)))
  where
  nn : ∀ a N → + 0 ≤ a → a ≡ ℤ.- (+ N) → a ≡ + 0
  nn a zero _ e = e
  nn (+ n) (suc N) _ ()
  nn -[1+ n ] N ()

coprime-square-nonneg : ∀ {a b c} → + 0 ≤ a → Coprime a b → a ℤ.* b ≡ c ℤ.* c → Σ ℤ λ d → a ≡ d ℤ.* d
coprime-square-nonneg {a} {b} {c} 0≤a cop ab with coprime-square {a} {b} {c} cop ab
... | inj₁ r = r
... | inj₂ (d , eq) = + 0 , nonneg-neg-square {a} {d} 0≤a eq

------------------------------------------------------------------------
-- h·h ∣ z·z implies h ∣ z

private
  sq-split : ∀ g x → (g ℤ.* x) ℤ.* (g ℤ.* x) ≡ g ℤ.* (g ℤ.* (x ℤ.* x))
  sq-split = solve-∀

  sq-split3 : ∀ g x k → ((g ℤ.* x) ℤ.* (g ℤ.* x)) ℤ.* k ≡ g ℤ.* (g ℤ.* (x ℤ.* (x ℤ.* k)))
  sq-split3 = solve-∀

  unit-from : ∀ h₁ z₁ k → Coprime h₁ z₁ → z₁ ℤ.* z₁ ≡ h₁ ℤ.* (h₁ ℤ.* k) →
    Σ ℤ λ i → h₁ ℤ.* i ≡ + 1
  unit-from h₁ z₁ k cop e with CP.coprime-* {h₁} {z₁} {z₁} cop cop
  ... | s , t , st = s ℤ.+ t ℤ.* (h₁ ℤ.* k) , trans (lem h₁ k s t) (trans (cong (λ q → s ℤ.* h₁ ℤ.+ t ℤ.* q) (sym e)) st)
    where
    lem : ∀ h₁ k s t → h₁ ℤ.* (s ℤ.+ t ℤ.* (h₁ ℤ.* k)) ≡ s ℤ.* h₁ ℤ.+ t ℤ.* (h₁ ℤ.* (h₁ ℤ.* k))
    lem = solve-∀

  finish : ∀ g h₁ z₁ i → h₁ ℤ.* i ≡ + 1 → g ℤ.* z₁ ≡ (g ℤ.* h₁) ℤ.* (i ℤ.* z₁)
  finish g h₁ z₁ i hi = trans (cong (g ℤ.*_) (sym (ZP.*-identityˡ z₁))) (trans (cong (λ q → g ℤ.* (q ℤ.* z₁)) (sym hi)) (lem g h₁ i z₁))
    where
    lem : ∀ g h i z → g ℤ.* ((h ℤ.* i) ℤ.* z) ≡ (g ℤ.* h) ℤ.* (i ℤ.* z)
    lem = solve-∀

square-divides : ∀ {h z k} → z ℤ.* z ≡ (h ℤ.* h) ℤ.* k → Σ ℤ λ w → z ≡ h ℤ.* w
square-divides {h} {z} {k} e = go (gcdZ h z)
  where
  go : GCD h z → Σ ℤ λ w → z ≡ h ℤ.* w
  go G with GCD.g G ZP.≟ + 0
  ... | yes g0 = + 0 , trans (GCD.b≈ G) (trans (cong (ℤ._* GCD.b₁ G) g0) (sym (ZP.*-zeroʳ h)))
  ... | no g≢0 = i ℤ.* GCD.b₁ G , trans (GCD.b≈ G) (trans (finish g h₁ z₁ i (proj₂ iu)) (cong (ℤ._* (i ℤ.* z₁)) (sym (GCD.a≈ G))))
    where
    g = GCD.g G
    h₁ = GCD.a₁ G
    z₁ = GCD.b₁ G
    e1 : g ℤ.* (g ℤ.* (z₁ ℤ.* z₁)) ≡ g ℤ.* (g ℤ.* (h₁ ℤ.* (h₁ ℤ.* k)))
    e1 = trans (sym (sq-split g z₁)) (trans (trans (cong₂ ℤ._*_ (sym (GCD.b≈ G)) (sym (GCD.b≈ G))) (trans e (cong (λ q → (q ℤ.* q) ℤ.* k) (GCD.a≈ G)))) (sq-split3 g h₁ k))
    zz-eq : z₁ ℤ.* z₁ ≡ h₁ ℤ.* (h₁ ℤ.* k)
    zz-eq = cancelZ g≢0 (cancelZ g≢0 e1)
    iu = unit-from h₁ z₁ k (GCD.s G , GCD.t G , GCD.unit G) zz-eq
    i = proj₁ iu
