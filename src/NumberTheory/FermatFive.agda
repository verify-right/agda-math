{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Fermat's Last Theorem for exponent 5
--
--   `fermat-five`:     x⁵ + y⁵ ≠ z⁵           for integers x, y, z ≠ 0.
--   `fermat-five-mul`: x^(5(k+1)) + y^(5(k+1)) ≠ z^(5(k+1)) for x, y, z ≠ 0.
--
-- All three integers must be nonzero: x⁵ + (−x)⁵ = 0⁵.
--
-- The case x, y coprime and 5 ∣ z (`coprime5-div5`) is the first step of
-- the descent in ℤ[φ] (φ² = φ + 1).  Let x⁵ + y⁵ = z⁵ and put p = xy.
--  1. 5 ∣ x + y (`five-divides-sum`); write x + y = 5r.
--  2. With a = (10r² − p) + 5r²·φ, z⁵ = 25r·N a (`sum-fifth-start`) and
--     25r is coprime to N a (`coprime-start`).  Hence 25r = w⁵ and
--     N a is a fifth power (`integer-coprime-odd-power`).
--  3. r ≠ 0 since z ≠ 0.  Also 5 ∣ r: 5⁵ ∣ z⁵ = 25r·N a gives
--     5 ∣ r·N a, and 5 is coprime to N a.
--  4. So a is admissible (`GoldenDescent.Admissible`): im a = 5r² > 0,
--     25 ∣ 5r², 5·im a = 25r·r is coprime to N a, and
--     5³·im a = (25r)² = (w²)⁵.  This contradicts `no-admissible`.
-- The reduction from arbitrary solutions to this case is
-- `NumberTheory.FermatFiveReduction`.
--
-- Counterpart of `start`, `start_norm`, `start_coprime` and
-- `multiple_case` in `GoldenFive.lean` (FLT Short project, Lean 4 /
-- Mathlib).  We have not compiled the Lean file.
------------------------------------------------------------------------
module NumberTheory.FermatFive where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; -_; _<_; +<+)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; sym; trans)
open import Algebra.CoprimePowerInteger using (cancelZ; integer-coprime-odd-power)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import NumberTheory.PowerDivides using (pow-nz)
open import NumberTheory.GoldenFifthPower using (div5)
open import NumberTheory.GoldenDescent using (Admissible; no-admissible)
open import NumberTheory.FirstAdmissibleIdentities
  using (Nφ; a-re; a-im; sum-fifth-start; coprime-start; five-divides-sum)
import NumberTheory.FermatFiveReduction as Red

------------------------------------------------------------------------
-- Small lemmas

private
  -- Coprime 25r n gives Coprime 5 n and Coprime r n.
  cop-5 : ∀ {r n} → Coprime (+ 25 * r) n → Coprime (+ 5) n
  cop-5 {r} {n} (s , t , e) = s * (+ 5 * r) , t , trans (lem s t r n) e
    where
    lem : ∀ s t r n → (s * (+ 5 * r)) * + 5 + t * n ≡ s * (+ 25 * r) + t * n
    lem = solve-∀

  cop-r : ∀ {r n} → Coprime (+ 25 * r) n → Coprime r n
  cop-r {r} {n} (s , t , e) = s * + 25 , t , trans (lem s t r n) e
    where
    lem : ∀ s t r n → (s * + 25) * r + t * n ≡ s * (+ 25 * r) + t * n
    lem = solve-∀

  -- Coprime 25r n gives Coprime (5·(5r²)) n.
  cop-im : ∀ {r n} → Coprime (+ 25 * r) n → Coprime (+ 5 * (+ 5 * (r * r))) n
  cop-im {r} {n} c = P.subst (λ w → Coprime w n) (sym (lem r))
    (CP.coprime-sym (CP.coprime-* (CP.coprime-sym c) (CP.coprime-sym (cop-r c))))
    where
    lem : ∀ r → + 5 * (+ 5 * (r * r)) ≡ (+ 25 * r) * r
    lem = solve-∀

  -- r ≠ 0 gives r·r > 0, in the form r·r = k + 1.
  sq-pos : ∀ r → r ≢ + 0 → Σ ℕ λ k → r * r ≡ + suc k
  sq-pos (+ zero) r≢0 = ⊥-elim (r≢0 refl)
  sq-pos (+ suc n) _ = n ℕ.+ n ℕ.* suc n , refl
  sq-pos -[1+ n ] _ = n ℕ.+ n ℕ.* suc n , refl

  pos-im : ∀ r → r ≢ + 0 → + 0 < + 5 * (r * r)
  pos-im r r≢0 with sq-pos r r≢0
  ... | k , h = P.subst (+ 0 <_) (cong (+ 5 *_) (sym h)) (+<+ (s≤s z≤n))

  -- 5³·(5r²) = (25r)² = (w²)⁵ when 25r = w⁵.
  second-lem : ∀ r w → + 25 * r ≡ CP.pow w 5 →
    CP.pow (+ 5) 3 * (+ 5 * (r * r)) ≡ CP.pow (w * w) 5
  second-lem r w h = trans (lem1 r) (trans (cong (λ u → u * u) h) (lem2 w))
    where
    lem1 : ∀ r → (+ 5 * (+ 5 * (+ 5 * + 1))) * (+ 5 * (r * r)) ≡ (+ 25 * r) * (+ 25 * r)
    lem1 = solve-∀
    lem2 : ∀ w → CP.pow w 5 * CP.pow w 5 ≡ CP.pow (w * w) 5
    lem2 w = sym (CP.pow-* w w 5)

  -- 25·(r·N) = z⁵ for z = 5q gives r·N = 5·(25 q⁵).
  five-r-N : ∀ q r n → (+ 25 * r) * n ≡ CP.pow (q * + 5) 5 → r * n ≡ + 5 * (+ 25 * CP.pow q 5)
  five-r-N q r n h = cancelZ {+ 25} (λ ()) (trans (lem1 r n) (trans h (lem2 q)))
    where
    lem1 : ∀ r n → + 25 * (r * n) ≡ (+ 25 * r) * n
    lem1 = solve-∀
    lem2 : ∀ q → (q * + 5) * ((q * + 5) * ((q * + 5) * ((q * + 5) * ((q * + 5) * + 1))))
      ≡ + 25 * (+ 5 * (+ 25 * (q * (q * (q * (q * (q * + 1)))))))
    lem2 = solve-∀

  deep-lem : ∀ m → + 5 * ((+ 5 * m) * (+ 5 * m)) ≡ + 25 * (+ 5 * (m * m))
  deep-lem = solve-∀

------------------------------------------------------------------------
-- The coprime case with 5 ∣ z

coprime5-div5 : ∀ x y z → Coprime x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 →
  (Σ ℤ λ q → z ≡ q * + 5) → CP.pow x 5 + CP.pow y 5 ≢ CP.pow z 5
coprime5-div5 x y z cop x≢0 y≢0 z≢0 (q , hz) e = stage (five-divides-sum {x} {y} {z} {q} e hz)
  where
  stage : (Σ ℤ λ r → x + y ≡ + 5 * r) → ⊥
  stage (r , hr) = no-admissible _ adm
    where
    n : ℤ
    n = Nφ (a-re r (x * y)) (a-im r)
    prod : (+ 25 * r) * n ≡ CP.pow z 5
    prod = trans (sym (sum-fifth-start x y r hr)) e
    c : Coprime (+ 25 * r) n
    c = coprime-start x y r cop hr
    od : (Σ ℤ λ w → + 25 * r ≡ CP.pow w 5) × (Σ ℤ λ s → n ≡ CP.pow s 5)
    od = integer-coprime-odd-power (+ 25 * r) n z 2 c prod
    r≢0 : r ≢ + 0
    r≢0 r0 = pow-nz {z} 5 z≢0 (trans (sym prod) (cong (λ u → (+ 25 * u) * n) r0))
    prod5 : r * n ≡ + 5 * (+ 25 * CP.pow q 5)
    prod5 = five-r-N q r n (P.subst (λ u → (+ 25 * r) * n ≡ CP.pow u 5) hz prod)
    c5 : Coprime (+ 5) n
    c5 = cop-5 c
    s t : ℤ
    s = proj₁ c5
    t = proj₁ (proj₂ c5)
    div : r ≡ + 5 * (s * r + t * (+ 25 * CP.pow q 5))
    div = div5 s t n r (+ 25 * CP.pow q 5) (proj₂ (proj₂ c5)) prod5
    m : ℤ
    m = s * r + t * (+ 25 * CP.pow q 5)
    adm : Admissible (a-re r (x * y) , a-im r)
    adm = record
      { pos = pos-im r r≢0
      ; deep = + 5 * (m * m) , trans (cong (λ u → + 5 * (u * u)) div) (deep-lem m)
      ; cop = cop-im c
      ; first = proj₂ od
      ; second = 3 , proj₁ (proj₁ od) * proj₁ (proj₁ od) , second-lem r (proj₁ (proj₁ od)) (proj₂ (proj₁ od))
      }

------------------------------------------------------------------------
-- Fermat's Last Theorem for exponent 5

open Red.WithDescent coprime5-div5 public using (coprime5; fermat-five; fermat-five-mul)
