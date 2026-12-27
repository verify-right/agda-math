{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Fermat's Last Theorem for exponent 5: reduction to coprime solutions
-- with 5 ∣ z
--
-- Module parameter (the descent, proved elsewhere):
--
--   Coprime5-div5 : x, y coprime, x, y, z ≠ 0, 5 ∣ z  ⇒  x⁵ + y⁵ ≠ z⁵.
--
-- Consequences, for integers x, y, z ≠ 0:
--
--   `coprime5`:       Coprime x y  ⇒  x⁵ + y⁵ ≠ z⁵.
--   `fermat-five`:    x⁵ + y⁵ ≠ z⁵.
--   `fermat-five-mul`: x^(5(k+1)) + y^(5(k+1)) ≠ z^(5(k+1)).
--
-- Proof.
--  1. (`coprime5`) By `NumberTheory.FifthPowerResidues.five-divides-one`,
--     5 divides x, y or z.  If x⁵ + y⁵ = z⁵ with x, y coprime, then x, z and
--     y, z are coprime too (`coprime-add`, `coprime-root`).  If 5 ∣ x, then
--     z⁵ + (−y)⁵ = x⁵ is a solution with 5 ∣ x in the last place; if 5 ∣ y,
--     z⁵ + (−x)⁵ = y⁵ is.
--  2. (`fermat-five`) Divide by g = gcd(x, y).  Then g⁵ ∣ z⁵, so g ∣ z
--     (`NumberTheory.PowerDivides.power-divides`) and (x/g, y/g, z/g) is a
--     solution with x/g, y/g coprime.
--  3. (`fermat-five-mul`) x^(5m) = (x^m)⁵.
--
-- The structure follows `NumberTheory.FermatFour` (gcd reduction and
-- exponent multiples).  The case split and the sign change correspond to
-- the lemma `one_multiple` and its use in the formal proof of Fermat's Last
-- Theorem for n = 5 in the project "FLT Short" (file GoldenFive.lean).  This
-- module has not been compiled against that file.
------------------------------------------------------------------------
module NumberTheory.FermatFiveReduction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (gcdZ; cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime; GCD)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import NumberTheory.PowerDivides using (pow-nz; pow-mul; power-divides)
open import NumberTheory.FifthPowerResidues using (five-divides-one)

------------------------------------------------------------------------
-- Coprimality of the terms of a solution

private
  -- Coprime y b gives Coprime y (b + y⁵).
  coprime-add : ∀ {y b} → Coprime y b → Coprime y (b + CP.pow y 5)
  coprime-add {y} {b} (s , t , e) = s + - (t * CP.pow y 4) , t , trans (lem s t y (CP.pow y 4) b) e
    where
    lem : ∀ s t y p b → (s + - (t * p)) * y + t * (b + y * p) ≡ s * y + t * b
    lem = solve-∀

  -- Coprime y (z⁵) gives Coprime y z.
  coprime-root : ∀ {y z} → Coprime y (CP.pow z 5) → Coprime y z
  coprime-root {y} {z} (s , t , e) = s , t * CP.pow z 4 , trans (cong (λ q → s * y + q) (lem t (CP.pow z 4) z)) e
    where
    lem : ∀ t p z → t * p * z ≡ t * (z * p)
    lem = solve-∀

  cop-neg-right : ∀ {x y} → Coprime x y → Coprime x (- y)
  cop-neg-right {x} {y} (s , t , e) = s , - t , trans (lem s t x y) e
    where
    lem : ∀ s t x y → s * x + - t * - y ≡ s * x + t * y
    lem = solve-∀

  pow5-neg : ∀ y → CP.pow (- y) 5 ≡ - CP.pow y 5
  pow5-neg = lem
    where
    lem : ∀ y → (- y) * ((- y) * ((- y) * ((- y) * ((- y) * + 1)))) ≡ - (y * (y * (y * (y * (y * + 1)))))
    lem = solve-∀

  neg-nz : ∀ {y} → y ≢ + 0 → - y ≢ + 0
  neg-nz {y} y≢0 e = y≢0 (trans (sym (ZP.neg-involutive y)) (cong -_ e))

  -- a + b = c gives c + (−b) = a, and c + (−a) = b.
  sub-r : ∀ {a b c} → a + b ≡ c → c + - b ≡ a
  sub-r {a} {b} {c} e = trans (cong (λ w → w + - b) (sym e)) (lem a b)
    where
    lem : ∀ a b → a + b + - b ≡ a
    lem = solve-∀

  sub-l : ∀ {a b c} → a + b ≡ c → c + - a ≡ b
  sub-l {a} {b} {c} e = trans (cong (λ w → w + - a) (sym e)) (lem a b)
    where
    lem : ∀ a b → a + b + - a ≡ b
    lem = solve-∀

  -- x⁵ + y⁵ = z⁵ with x, y coprime: y and z are coprime.
  cop-yz : ∀ {x y z} → CP.pow x 5 + CP.pow y 5 ≡ CP.pow z 5 → Coprime x y → Coprime y z
  cop-yz {x} {y} {z} e cop =
    coprime-root {y} {z} (P.subst (Coprime y) e (coprime-add {y} {CP.pow x 5} (CP.coprime-pow {y} {x} 5 (CP.coprime-sym cop))))

  cop-xz : ∀ {x y z} → CP.pow x 5 + CP.pow y 5 ≡ CP.pow z 5 → Coprime x y → Coprime x z
  cop-xz {x} {y} {z} e cop = cop-yz {y} {x} {z} (trans (ZP.+-comm (CP.pow y 5) (CP.pow x 5)) e) (CP.coprime-sym cop)

------------------------------------------------------------------------
-- The descent, as a parameter

module WithDescent
  (Coprime5-div5 : ∀ x y z → Coprime x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 →
     (Σ ℤ λ q → z ≡ q * + 5) → CP.pow x 5 + CP.pow y 5 ≢ CP.pow z 5)
  where

  -- Coprime solutions: 5 divides x, y or z (`five-divides-one`).
  coprime5 : ∀ x y z → Coprime x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → CP.pow x 5 + CP.pow y 5 ≢ CP.pow z 5
  coprime5 x y z cop x≢0 y≢0 z≢0 e = go (five-divides-one {x} {y} {z} e)
    where
    go : (Σ ℤ λ q → x ≡ q * + 5) ⊎ (Σ ℤ λ q → y ≡ q * + 5) ⊎ (Σ ℤ λ q → z ≡ q * + 5) → ⊥
    go (inj₁ dx) = Coprime5-div5 z (- y) x (cop-neg-right (CP.coprime-sym (cop-yz e cop))) z≢0 (neg-nz y≢0) x≢0 dx
      (trans (cong (λ w → CP.pow z 5 + w) (pow5-neg y)) (sub-r e))
    go (inj₂ (inj₁ dy)) = Coprime5-div5 z (- x) y (cop-neg-right (CP.coprime-sym (cop-xz e cop))) z≢0 (neg-nz x≢0) y≢0 dy
      (trans (cong (λ w → CP.pow z 5 + w) (pow5-neg x)) (sub-l e))
    go (inj₂ (inj₂ dz)) = Coprime5-div5 x y z cop x≢0 y≢0 z≢0 dz e

  private
    scale5 : ∀ g a b → CP.pow (g * a) 5 + CP.pow (g * b) 5 ≡ CP.pow g 5 * (CP.pow a 5 + CP.pow b 5)
    scale5 g a b = trans (cong₂ _+_ (CP.pow-* g a 5) (CP.pow-* g b 5)) (sym (ZP.*-distribˡ-+ (CP.pow g 5) (CP.pow a 5) (CP.pow b 5)))

    reduce : ∀ {x y z} → GCD x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → CP.pow x 5 + CP.pow y 5 ≡ CP.pow z 5 → ⊥
    reduce {x} {y} {z} G x≢0 y≢0 z≢0 e with GCD.g G ZP.≟ + 0
    ... | yes g0 = x≢0 (trans (GCD.a≈ G) (trans (cong (λ u → u * GCD.a₁ G) g0) (ZP.*-zeroˡ (GCD.a₁ G))))
    ... | no g≢0 = go (power-divides 4 {g} {z} {K} zz)
      where
      g = GCD.g G
      a = GCD.a₁ G
      b = GCD.b₁ G
      K = CP.pow a 5 + CP.pow b 5
      zz : CP.pow z 5 ≡ CP.pow g 5 * K
      zz = trans (sym e) (trans (cong₂ (λ u v → CP.pow u 5 + CP.pow v 5) (GCD.a≈ G) (GCD.b≈ G)) (scale5 g a b))
      a≢0 : a ≢ + 0
      a≢0 a0 = x≢0 (trans (GCD.a≈ G) (trans (cong (g *_) a0) (ZP.*-zeroʳ g)))
      b≢0 : b ≢ + 0
      b≢0 b0 = y≢0 (trans (GCD.b≈ G) (trans (cong (g *_) b0) (ZP.*-zeroʳ g)))
      go : (Σ ℤ λ w → z ≡ g * w) → ⊥
      go (w , hz) = coprime5 a b w (GCD.s G , GCD.t G , GCD.unit G) a≢0 b≢0 w≢0 (cancelZ (pow-nz 5 g≢0) (trans (sym zz) zw))
        where
        zw : CP.pow z 5 ≡ CP.pow g 5 * CP.pow w 5
        zw = trans (CP.pow-cong 5 hz) (CP.pow-* g w 5)
        w≢0 : w ≢ + 0
        w≢0 w0 = z≢0 (trans hz (trans (cong (g *_) w0) (ZP.*-zeroʳ g)))

  -- x⁵ + y⁵ ≠ z⁵ for nonzero integers.
  fermat-five : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → CP.pow x 5 + CP.pow y 5 ≢ CP.pow z 5
  fermat-five x y z x≢0 y≢0 z≢0 e = reduce {x} {y} {z} (gcdZ x y) x≢0 y≢0 z≢0 e

  -- x^(5(k+1)) + y^(5(k+1)) ≠ z^(5(k+1)) for nonzero integers.
  fermat-five-mul : ∀ k x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 →
    CP.pow x (5 ℕ.* suc k) + CP.pow y (5 ℕ.* suc k) ≢ CP.pow z (5 ℕ.* suc k)
  fermat-five-mul k x y z x≢0 y≢0 z≢0 e =
    fermat-five (CP.pow x m) (CP.pow y m) (CP.pow z m) (pow-nz m x≢0) (pow-nz m y≢0) (pow-nz m z≢0)
      (trans (cong₂ _+_ (sym (hp x)) (sym (hp y))) (trans e (hp z)))
    where
    m = suc k
    hp : ∀ x → CP.pow x (5 ℕ.* m) ≡ CP.pow (CP.pow x m) 5
    hp x = trans (cong (CP.pow x) (NP.*-comm 5 m)) (pow-mul x m 5)
