{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- The first admissible element of the descent for Fermat's n = 5
--
-- Let x⁵ + y⁵ = z⁵ with x, y coprime and 5 ∣ z.  Write p = xy.  In the
-- integer coordinates (u, v) of u + vφ (φ² = φ + 1) and
-- N(u, v) = u² + uv − v²:
--
--  * `five-divides-sum`: 5 ∣ x + y, since (x + y)⁵ = x⁵ + y⁵ + 5·xy·(…) and
--    5 is prime (`five-divides-pow`).  Write x + y = 5r.
--  * `norm-start`: for a = (10r² − p, 5r²),
--        N a = p² + (25r³ − 5rp)·5r.
--  * `sum-fifth-start`: if x + y = 5r, then x⁵ + y⁵ = 25r·N a.
--  * `coprime-start`: if x, y are coprime and x + y = 5r, then 25r is
--    coprime to N a, because 5r = x + y is coprime to p = xy.
--
-- Counterpart of the lemmas `start`, `start_norm` and `start_coprime` of the
-- formal proof of Fermat's Last Theorem for n = 5 in the project "FLT
-- Short" (file GoldenFive.lean).  This module has not been compiled against
-- that file.  The identities were checked numerically before the proofs.
------------------------------------------------------------------------
module NumberTheory.FirstAdmissibleIdentities where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
import Data.Nat.Primality as Pr
import Data.Nat.Divisibility as ND
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_; ∣_∣)
import Data.Integer.Properties as ZP
import Data.Integer.Divisibility.Signed as ZD
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

------------------------------------------------------------------------
-- The norm form and the coordinates of a

-- N(u + vφ) = u² + uv − v².
Nφ : ℤ → ℤ → ℤ
Nφ u v = u * u + u * v + - (v * v)

-- a = (10r² − p) + 5r²·φ.
a-re : ℤ → ℤ → ℤ
a-re r p = + 10 * (r * r) + - p

a-im : ℤ → ℤ
a-im r = + 5 * (r * r)

-- N a = p² + (25r³ − 5rp)·5r.
norm-start : ∀ r p → Nφ (a-re r p) (a-im r) ≡ p * p + (+ 25 * (r * (r * r)) + - (+ 5 * (r * p))) * (+ 5 * r)
norm-start = lem
  where
  lem : ∀ r p → (+ 10 * (r * r) + - p) * (+ 10 * (r * r) + - p) + (+ 10 * (r * r) + - p) * (+ 5 * (r * r)) + - ((+ 5 * (r * r)) * (+ 5 * (r * r)))
    ≡ p * p + (+ 25 * (r * (r * r)) + - (+ 5 * (r * p))) * (+ 5 * r)
  lem = solve-∀

private
  -- w⁵ unfolded.
  P5 : ℤ → ℤ
  P5 w = w * (w * (w * (w * (w * + 1))))

  pow5 : ∀ w → CP.pow w 5 ≡ P5 w
  pow5 w = refl

-- x + y = 5r gives x⁵ + y⁵ = 25r·N a, where a has p = xy.
sum-fifth-start : ∀ x y r → x + y ≡ + 5 * r → CP.pow x 5 + CP.pow y 5 ≡ (+ 25 * r) * Nφ (a-re r (x * y)) (a-im r)
sum-fifth-start x y r h = P.subst (λ w → CP.pow x 5 + CP.pow w 5 ≡ (+ 25 * r) * Nφ (a-re r (x * w)) (a-im r)) (sym yeq) goal
  where
  yeq : y ≡ + 5 * r + - x
  yeq = trans (sym (lem1 x y)) (cong (λ w → w + - x) h)
    where
    lem1 : ∀ x y → x + y + - x ≡ y
    lem1 = solve-∀
  core : ∀ x r → P5 x + P5 (+ 5 * r + - x)
    ≡ (+ 25 * r) * ((x * (+ 5 * r + - x)) * (x * (+ 5 * r + - x))
        + (+ 25 * (r * (r * r)) + - (+ 5 * (r * (x * (+ 5 * r + - x))))) * (+ 5 * r))
  core = lem
    where
    lem : ∀ x r → x * (x * (x * (x * (x * + 1)))) + (+ 5 * r + - x) * ((+ 5 * r + - x) * ((+ 5 * r + - x) * ((+ 5 * r + - x) * ((+ 5 * r + - x) * + 1))))
      ≡ (+ 25 * r) * ((x * (+ 5 * r + - x)) * (x * (+ 5 * r + - x))
        + (+ 25 * (r * (r * r)) + - (+ 5 * (r * (x * (+ 5 * r + - x))))) * (+ 5 * r))
    lem = solve-∀
  goal : CP.pow x 5 + CP.pow (+ 5 * r + - x) 5 ≡ (+ 25 * r) * Nφ (a-re r (x * (+ 5 * r + - x))) (a-im r)
  goal = trans (core x r) (cong (λ w → (+ 25 * r) * w) (sym (norm-start r (x * (+ 5 * r + - x)))))

------------------------------------------------------------------------
-- Coprimality of 25r and N a

private
  -- x, y coprime gives x + y coprime to x and to y, hence to xy.
  cop-sum-prod : ∀ {x y} → Coprime x y → Coprime (x + y) (x * y)
  cop-sum-prod {x} {y} (s , t , e) = CP.coprime-* {x + y} {x} {y} (t , s + - t , trans (lem1 s t x y) e) (s , t + - s , trans (lem2 s t x y) e)
    where
    lem1 : ∀ s t x y → t * (x + y) + (s + - t) * x ≡ s * x + t * y
    lem1 = solve-∀
    lem2 : ∀ s t x y → s * (x + y) + (t + - s) * y ≡ s * x + t * y
    lem2 = solve-∀

  -- Coprime S p gives Coprime S (p·p + k·S).
  cop-shift : ∀ {S p k} → Coprime S p → Coprime S (p * p + k * S)
  cop-shift {S} {p} {k} c = go (CP.coprime-* {S} {p} {p} c c)
    where
    go : Coprime S (p * p) → Coprime S (p * p + k * S)
    lem : ∀ u t k S p → (u + - (t * k)) * S + t * (p * p + k * S) ≡ u * S + t * (p * p)
    lem = solve-∀
    go (u , t , e) = u + - (t * k) , t , trans (lem u t k S p) e

  -- Coprime (5r) n gives Coprime n 5.
  cop-five : ∀ {r n} → Coprime (+ 5 * r) n → Coprime n (+ 5)
  cop-five {r} {n} (s , t , e) = t , s * r , trans (lem s t r n) e
    where
    lem : ∀ s t r n → t * n + (s * r) * + 5 ≡ s * (+ 5 * r) + t * n
    lem = solve-∀

  -- Coprime (5r) n gives Coprime (25r) n.
  cop-25 : ∀ {r n} → Coprime (+ 5 * r) n → Coprime (+ 25 * r) n
  cop-25 {r} {n} c = P.subst (λ w → Coprime w n) (sym (lem r)) (CP.coprime-sym (CP.coprime-* {n} {+ 5} {+ 5 * r} (cop-five c) (CP.coprime-sym c)))
    where
    lem : ∀ r → + 25 * r ≡ + 5 * (+ 5 * r)
    lem = solve-∀

-- x, y coprime and x + y = 5r: 25r is coprime to N a.
coprime-start : ∀ x y r → Coprime x y → x + y ≡ + 5 * r → Coprime (+ 25 * r) (Nφ (a-re r (x * y)) (a-im r))
coprime-start x y r c h = cop-25 {r} (P.subst (λ w → Coprime w N) h (P.subst (Coprime (x + y)) eqN (cop-shift {x + y} {x * y} {k} (cop-sum-prod c))))
  where
  k = + 25 * (r * (r * r)) + - (+ 5 * (r * (x * y)))
  N = Nφ (a-re r (x * y)) (a-im r)
  eqN : (x * y) * (x * y) + k * (x + y) ≡ N
  eqN = trans (cong (λ w → (x * y) * (x * y) + k * w) h) (sym (norm-start r (x * y)))

------------------------------------------------------------------------
-- 5 ∣ x + y

private
  five-prime : Pr.Prime 5
  five-prime = from-yes (Pr.prime? 5)

  -- Euclid's lemma for 5 in ℤ.
  euclid5 : ∀ a b → + 5 ZD.∣ a * b → (+ 5 ZD.∣ a) ⊎ (+ 5 ZD.∣ b)
  euclid5 a b d with Pr.euclidsLemma ∣ a ∣ ∣ b ∣ five-prime (P.subst (5 ND.∣_) (ZP.abs-* a b) (ZD.∣⇒∣ᵤ d))
  ... | inj₁ h = inj₁ (ZD.∣ᵤ⇒∣ h)
  ... | inj₂ h = inj₂ (ZD.∣ᵤ⇒∣ h)

  -- 5 ∣ wⁿ⁺¹ gives 5 ∣ w.
  five-pow : ∀ n w → + 5 ZD.∣ CP.pow w (suc n) → + 5 ZD.∣ w
  five-pow zero w d = P.subst (+ 5 ZD.∣_) (ZP.*-identityʳ w) d
  five-pow (suc n) w d with euclid5 w (CP.pow w (suc n)) d
  ... | inj₁ h = h
  ... | inj₂ h = five-pow n w h

  -- (x + y)⁵ = x⁵ + y⁵ + 5·T, with T = xy(x³ + 2x²y + 2xy² + y³).
  T : ℤ → ℤ → ℤ
  T x y = (x * y) * (x * (x * x) + + 2 * (x * (x * y)) + + 2 * (x * (y * y)) + y * (y * y))

  expand : ∀ x y → P5 (x + y) ≡ P5 x + P5 y + T x y * + 5
  expand = lem
    where
    lem : ∀ x y → (x + y) * ((x + y) * ((x + y) * ((x + y) * ((x + y) * + 1))))
      ≡ x * (x * (x * (x * (x * + 1)))) + y * (y * (y * (y * (y * + 1))))
        + ((x * y) * (x * (x * x) + + 2 * (x * (x * y)) + + 2 * (x * (y * y)) + y * (y * y))) * + 5
    lem = solve-∀

  five-fifth : ∀ q T → P5 (q * + 5) + T * + 5 ≡ (+ 625 * P5 q + T) * + 5
  five-fifth = lem
    where
    lem : ∀ q T → (q * + 5) * ((q * + 5) * ((q * + 5) * ((q * + 5) * ((q * + 5) * + 1)))) + T * + 5
      ≡ (+ 625 * (q * (q * (q * (q * (q * + 1))))) + T) * + 5
    lem = solve-∀

-- If x⁵ + y⁵ = z⁵ and 5 ∣ z, then 5 ∣ x + y.
five-divides-sum : ∀ {x y z q} → CP.pow x 5 + CP.pow y 5 ≡ CP.pow z 5 → z ≡ q * + 5 →
  Σ ℤ λ r → x + y ≡ + 5 * r
five-divides-sum {x} {y} {z} {q} e hz = finish (five-pow 4 (x + y) d5)
  where
  pw : CP.pow (x + y) 5 ≡ (+ 625 * P5 q + T x y) * + 5
  pw = trans (expand x y) (trans (cong (λ w → w + T x y * + 5) (trans e (cong P5 hz))) (five-fifth q (T x y)))
  d5 : + 5 ZD.∣ CP.pow (x + y) 5
  d5 = ZD.divides (+ 625 * P5 q + T x y) pw
  finish : + 5 ZD.∣ (x + y) → Σ ℤ λ r → x + y ≡ + 5 * r
  finish (ZD.divides r h) = r , trans h (ZP.*-comm r (+ 5))
