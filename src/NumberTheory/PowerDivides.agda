{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- hⁿ⁺¹ ∣ zⁿ⁺¹ implies h ∣ z in ℤ
--
-- `power-divides`: if zⁿ⁺¹ = hⁿ⁺¹·k then z = h·w.  Write h = g·h₁,
-- z = g·z₁ with s·h₁ + t·z₁ = 1 (a gcd certificate).  Cancelling gⁿ⁺¹
-- gives z₁ⁿ⁺¹ = h₁·(h₁ⁿ·k), so h₁ divides z₁ⁿ⁺¹ and is coprime to it
-- (`Algebra.CoprimePower.coprime-pow`), hence is a unit.
--
-- Counterpart of the divisibility step in Mathlib `Int.pow_dvd_pow_iff`
-- (Mathlib/Algebra/GroupPower/Basic.lean, via `Int.pow_dvd_pow_iff`),
-- and of the case n = 1, `NumberTheory.CoprimeSquare.square-divides`.
-- Not compiled against Mathlib by us.
------------------------------------------------------------------------
module NumberTheory.PowerDivides where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (gcdZ; cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime; GCD)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

-- Powers of nonzero integers are nonzero.
pow-nz : ∀ {x} n → x ≢ + 0 → CP.pow x n ≢ + 0
pow-nz zero x≢0 ()
pow-nz {x} (suc n) x≢0 e with ZP.i*j≡0⇒i≡0∨j≡0 x e
... | inj₁ x0 = x≢0 x0
... | inj₂ p0 = pow-nz n x≢0 p0

-- x^(a·b) = (x^a)^b.
pow-mul : ∀ x a b → CP.pow x (a ℕ.* b) ≡ CP.pow (CP.pow x a) b
pow-mul x a zero = cong (CP.pow x) (NP.*-zeroʳ a)
pow-mul x a (suc b) = trans (cong (CP.pow x) (NP.*-suc a b)) (trans (CP.pow-+ x a (a ℕ.* b)) (cong (CP.pow x a ℤ.*_) (pow-mul x a b)))

private
  unit-from : ∀ n h₁ z₁ k → Coprime h₁ z₁ →
    CP.pow z₁ (suc n) ≡ h₁ ℤ.* (CP.pow h₁ n ℤ.* k) →
    Σ ℤ λ i → h₁ ℤ.* i ≡ + 1
  unit-from n h₁ z₁ k cop e with CP.coprime-pow {h₁} {z₁} (suc n) cop
  ... | s , t , st = s ℤ.+ t ℤ.* (CP.pow h₁ n ℤ.* k)
    , trans (lem h₁ (CP.pow h₁ n) k s t) (trans (cong (λ q → s ℤ.* h₁ ℤ.+ t ℤ.* q) (sym e)) st)
    where
    lem : ∀ h p k s t → h ℤ.* (s ℤ.+ t ℤ.* (p ℤ.* k)) ≡ s ℤ.* h ℤ.+ t ℤ.* (h ℤ.* (p ℤ.* k))
    lem = solve-∀

  finish : ∀ g h₁ z₁ i → h₁ ℤ.* i ≡ + 1 → g ℤ.* z₁ ≡ (g ℤ.* h₁) ℤ.* (i ℤ.* z₁)
  finish g h₁ z₁ i hi = trans (cong (g ℤ.*_) (sym (ZP.*-identityˡ z₁))) (trans (cong (λ q → g ℤ.* (q ℤ.* z₁)) (sym hi)) (lem g h₁ i z₁))
    where
    lem : ∀ g h i z → g ℤ.* ((h ℤ.* i) ℤ.* z) ≡ (g ℤ.* h) ℤ.* (i ℤ.* z)
    lem = solve-∀

  assoc4 : ∀ a b c d → (a ℤ.* (b ℤ.* c)) ℤ.* d ≡ a ℤ.* (b ℤ.* (c ℤ.* d))
  assoc4 = solve-∀

power-divides : ∀ n {h z k} → CP.pow z (suc n) ≡ CP.pow h (suc n) ℤ.* k → Σ ℤ λ w → z ≡ h ℤ.* w
power-divides n {h} {z} {k} e = go (gcdZ h z)
  where
  go : GCD h z → Σ ℤ λ w → z ≡ h ℤ.* w
  go G with GCD.g G ZP.≟ + 0
  ... | yes g0 = + 0 , trans (GCD.b≈ G) (trans (cong (ℤ._* GCD.b₁ G) g0) (sym (ZP.*-zeroʳ h)))
  ... | no g≢0 = i ℤ.* GCD.b₁ G , trans (GCD.b≈ G) (trans (finish g h₁ z₁ i (proj₂ iu)) (cong (ℤ._* (i ℤ.* z₁)) (sym (GCD.a≈ G))))
    where
    g = GCD.g G
    h₁ = GCD.a₁ G
    z₁ = GCD.b₁ G
    N = CP.pow g (suc n)
    lhs : CP.pow z (suc n) ≡ N ℤ.* CP.pow z₁ (suc n)
    lhs = trans (CP.pow-cong (suc n) (GCD.b≈ G)) (CP.pow-* g z₁ (suc n))
    rhs : CP.pow h (suc n) ℤ.* k ≡ N ℤ.* (h₁ ℤ.* (CP.pow h₁ n ℤ.* k))
    rhs = trans (cong (ℤ._* k) (trans (CP.pow-cong (suc n) (GCD.a≈ G)) (CP.pow-* g h₁ (suc n)))) (assoc4 N h₁ (CP.pow h₁ n) k)
    e1 : N ℤ.* CP.pow z₁ (suc n) ≡ N ℤ.* (h₁ ℤ.* (CP.pow h₁ n ℤ.* k))
    e1 = trans (sym lhs) (trans e rhs)
    zz-eq : CP.pow z₁ (suc n) ≡ h₁ ℤ.* (CP.pow h₁ n ℤ.* k)
    zz-eq = cancelZ (pow-nz (suc n) g≢0) e1
    iu = unit-from n h₁ z₁ k (GCD.s G , GCD.t G , GCD.unit G) zz-eq
    i = proj₁ iu
