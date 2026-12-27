{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Primitive Pythagorean triples over ℤ
--
-- `pythagorean-classification`: let a, b be coprime (s·a + t·b = 1),
-- a = 2p + 1 odd and c = +C ≥ 0 with a² + b² = c².  Then there are
-- M : ℕ and n : ℤ with s'·M + t'·n = 1 and
--
--     a = M² − n²,    c = M² + n²,    b = ±2·M·n.
--
-- Proof.  Not both a, b are odd (c² ≡ 2 mod 4), so b = 2w and c = 2q + 1.
-- Put u = q + p + 1 = (c + a)/2 and v = q − p = (c − a)/2.  Then
-- u·v = w², u + v = c, u − v = a, and u, v ≥ 0 (u·v ≥ 0 and u + v ≥ 0).
-- Coprimality is carried as Bézout identities: s·a + t·b = 1 gives
-- s'·a + t'·c = 1 (since c² = a² + b²), and substituting a = u − v,
-- c = u + v gives (s' + t')·u + (t' − s')·v = 1.
-- By `NumberTheory.CoprimeSquare.coprime-square-nonneg`, u = M² and v = n².
-- The converse is `pythagorean-converse`.
--
-- Counterpart of Mathlib `PythagoreanTriple.coprime_classification`
-- (Mathlib/NumberTheory/PythagoreanTriples.lean), mathlib4 revision
-- 35ec9f9683d3b0b7779e3c3cad1eee404e19498b.  The Mathlib statement
-- is an equivalence over ℤ with `Int.gcd x y = 1`, either leg first, z of
-- either sign and parity conditions on m, n; here a is the odd leg, c ≥ 0,
-- coprimality is the Bézout form and M ≥ 0.
------------------------------------------------------------------------
module NumberTheory.PythagoreanTriple where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_; _≤_; +≤+)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import NumberTheory.CoprimeSquare using (coprime-square-nonneg; sq-nat)

------------------------------------------------------------------------
-- Parity

Even Odd : ℤ → Set
Even x = Σ ℤ λ k → x ≡ + 2 * k
Odd x = Σ ℤ λ k → x ≡ + 2 * k + + 1

suc-pos : ∀ n → + suc n ≡ + n + + 1
suc-pos n = trans (ZP.pos-+ 1 n) (ZP.+-comm (+ 1) (+ n))

parity-ℕ : ∀ n → Even (+ n) ⊎ Odd (+ n)
parity-ℕ zero = inj₁ (+ 0 , refl)
parity-ℕ (suc n) with parity-ℕ n
... | inj₁ (k , e) = inj₂ (k , trans (suc-pos n) (cong (_+ + 1) e))
... | inj₂ (k , e) = inj₁ (k + + 1 , trans (trans (suc-pos n) (cong (_+ + 1) e)) (lem k))
  where
  lem : ∀ k → + 2 * k + + 1 + + 1 ≡ + 2 * (k + + 1)
  lem = solve-∀

parity : ∀ x → Even x ⊎ Odd x
parity (+ n) = parity-ℕ n
parity -[1+ n ] with parity-ℕ (suc n)
... | inj₁ (k , e) = inj₁ (- k , trans (cong -_ e) (lem k))
  where
  lem : ∀ k → - (+ 2 * k) ≡ + 2 * (- k)
  lem = solve-∀
... | inj₂ (k , e) = inj₂ (- k + -[1+ 0 ] , trans (cong -_ e) (lem k))
  where
  lem : ∀ k → - (+ 2 * k + + 1) ≡ + 2 * (- k + -[1+ 0 ]) + + 1
  lem = solve-∀

-- 2j = 1 is impossible.
no-half : ∀ j → + 2 * j ≡ + 1 → ⊥
no-half (+ n) e = absurd (NP.m*n≡1⇒m≡1 2 n (cong ∣_∣ (trans (ZP.pos-* 2 n) e)))
  where
  absurd : 2 ≡ 1 → ⊥
  absurd ()
no-half -[1+ n ] ()

even≢odd : ∀ k l → + 2 * k ≡ + 2 * l + + 1 → ⊥
even≢odd k l e = no-half (k + - l) (trans (r1 k l) (trans (cong (λ q → q + - (+ 2 * l)) e) (r2 l)))
  where
  r1 : ∀ k l → + 2 * (k + - l) ≡ + 2 * k + - (+ 2 * l)
  r1 = solve-∀
  r2 : ∀ l → (+ 2 * l + + 1) + - (+ 2 * l) ≡ + 1
  r2 = solve-∀

------------------------------------------------------------------------
-- Squares modulo 4

private
  2≢0 : ¬ (+ 2 ≡ + 0)
  2≢0 ()

  4≢0 : ¬ (+ 4 ≡ + 0)
  4≢0 ()

  odd-odd-sum : ∀ p r → (+ 2 * p + + 1) * (+ 2 * p + + 1) + (+ 2 * r + + 1) * (+ 2 * r + + 1)
    ≡ + 2 * (+ 2 * (p * p + p + (r * r + r)) + + 1)
  odd-odd-sum = solve-∀

  odd-even-sum : ∀ p w → (+ 2 * p + + 1) * (+ 2 * p + + 1) + (+ 2 * w) * (+ 2 * w)
    ≡ + 2 * (+ 2 * (p * p + p + w * w)) + + 1
  odd-even-sum = solve-∀

  sq-even : ∀ q → (+ 2 * q) * (+ 2 * q) ≡ + 2 * (+ 2 * (q * q))
  sq-even = solve-∀

  sq-odd : ∀ q → (+ 2 * q + + 1) * (+ 2 * q + + 1) ≡ + 2 * (+ 2 * (q * q) + + 2 * q) + + 1
  sq-odd = solve-∀

-- a² + b² = c² with a, b both odd is impossible.
not-both-odd : ∀ {a b c} → Odd a → Odd b → a * a + b * b ≡ c * c → ⊥
not-both-odd {a} {b} {c} (p , ha) (r , hb) e with parity c
... | inj₁ (q , hc) = even≢odd (q * q) (p * p + p + (r * r + r)) (sym (cancelZ 2≢0 eq))
  where
  eq = trans (sym (trans (cong₂ (λ x y → x * x + y * y) ha hb) (odd-odd-sum p r))) (trans e (trans (cong (λ x → x * x) hc) (sq-even q)))
... | inj₂ (q , hc) = even≢odd (+ 2 * (p * p + p + (r * r + r)) + + 1) (+ 2 * (q * q) + + 2 * q) eq
  where
  eq = trans (sym (trans (cong₂ (λ x y → x * x + y * y) ha hb) (odd-odd-sum p r))) (trans e (trans (cong (λ x → x * x) hc) (sq-odd q)))

-- If a is odd, then b is even and c is odd.
parity-split : ∀ {a b c} → Odd a → a * a + b * b ≡ c * c →
  Σ ℤ λ w → Σ ℤ λ q → (b ≡ + 2 * w) × (c ≡ + 2 * q + + 1)
parity-split {a} {b} {c} oa e with parity b
... | inj₂ ob = ⊥-elim (not-both-odd {a} {b} {c} oa ob e)
... | inj₁ (w , hb) with parity c
...   | inj₂ (q , hc) = w , q , hb , hc
...   | inj₁ (q , hc) = ⊥-elim (even≢odd (+ 2 * (q * q)) (+ 2 * (proj₁ oa * proj₁ oa + proj₁ oa + w * w)) (sym eq))
  where
  p = proj₁ oa
  eq = trans (sym (trans (cong₂ (λ x y → x * x + y * y) (proj₂ oa) hb) (odd-even-sum p w))) (trans e (trans (cong (λ x → x * x) hc) (sq-even q)))

------------------------------------------------------------------------
-- Coprimality as ring identities

cop-sq : ∀ {x y} → Coprime x y → Coprime (x * x) (y * y)
cop-sq {x} {y} cop = CP.coprime-sym (CP.coprime-* {y * y} {x} {x} c2 c2)
  where
  c1 : Coprime x (y * y)
  c1 = CP.coprime-* {x} {y} {y} cop cop
  c2 : Coprime (y * y) x
  c2 = CP.coprime-sym c1

cop-root : ∀ {x y} → Coprime (x * x) (y * y) → Coprime x y
cop-root {x} {y} (s , t , e) = s * x , t * y , trans (lem s t x y) e
  where
  lem : ∀ s t x y → s * x * x + t * y * y ≡ s * (x * x) + t * (y * y)
  lem = solve-∀

cop-root-right : ∀ {x y} → Coprime x (y * y) → Coprime x y
cop-root-right {x} {y} (s , t , e) = s , t * y , trans (lem s t x y) e
  where
  lem : ∀ s t x y → s * x + t * y * y ≡ s * x + t * (y * y)
  lem = solve-∀

-- a² + b² = c² and a ⊥ b give a ⊥ c.
cop-hyp : ∀ {a b c} → Coprime a b → c * c ≡ a * a + b * b → Coprime a c
cop-hyp {a} {b} {c} cop e with CP.coprime-* {a} {b} {b} cop cop
... | s , t , st = cop-root-right {a} {c} (s + - (t * a) , t , trans (trans (cong (λ q → (s + - (t * a)) * a + t * q) e) (lem s t a b)) st)
  where
  lem : ∀ s t a b → (s + - (t * a)) * a + t * (a * a + b * b) ≡ s * a + t * (b * b)
  lem = solve-∀

-- u + v = c and u − v = a turn a Bézout identity for (a, c) into one for (u, v).
cop-uv : ∀ {a c u v} → Coprime a c → a ≡ u + - v → c ≡ u + v → Coprime u v
cop-uv {a} {c} {u} {v} (s , t , e) ha hc =
  s + t , t + - s , trans (lem s t u v) (trans (cong₂ (λ x y → s * x + t * y) (sym ha) (sym hc)) e)
  where
  lem : ∀ s t u v → (s + t) * u + (t + - s) * v ≡ s * (u + - v) + t * (u + v)
  lem = solve-∀

------------------------------------------------------------------------
-- u, v ≥ 0 from u + v = c ≥ 0 and u·v = w²

private
  nonneg-pair : ∀ u v w C → + C ≡ u + v → u * v ≡ w * w → (+ 0 ≤ u) × (+ 0 ≤ v)
  nonneg-pair (+ U) (+ V) w C e uv = +≤+ ℕ.z≤n , +≤+ ℕ.z≤n
  nonneg-pair -[1+ U ] -[1+ V ] w C () uv
  nonneg-pair (+ zero) -[1+ V ] w C () uv
  nonneg-pair (+ suc U) -[1+ V ] w C e uv with trans uv (sq-nat w)
  ... | ()
  nonneg-pair -[1+ U ] (+ zero) w C () uv
  nonneg-pair -[1+ U ] (+ suc V) w C e uv with trans uv (sq-nat w)
  ... | ()

------------------------------------------------------------------------
-- Square roots up to sign

sq-pm : ∀ {w x} → w * w ≡ x * x → (w ≡ x) ⊎ (w ≡ - x)
sq-pm {w} {x} e with ZP.i*j≡0⇒i≡0∨j≡0 (w + - x) {w + x} (trans (lem w x) (trans (cong (λ q → q + - (x * x)) e) (ZP.+-inverseʳ (x * x))))
  where
  lem : ∀ w x → (w + - x) * (w + x) ≡ w * w + - (x * x)
  lem = solve-∀
... | inj₁ p = inj₁ (ZP.i-j≡0⇒i≡j w x p)
... | inj₂ p = inj₂ (ZP.i-j≡0⇒i≡j w (- x) (trans (cong (λ q → w + q) (ZP.neg-involutive x)) p))

rep-ℕ : ∀ m → Σ ℕ λ M → (m ≡ + M) ⊎ (m ≡ - (+ M))
rep-ℕ (+ n) = n , inj₁ refl
rep-ℕ -[1+ n ] = suc n , inj₂ refl

sq-rep : ∀ {m M} → (m ≡ + M) ⊎ (m ≡ - (+ M)) → m * m ≡ + M * + M
sq-rep (inj₁ refl) = refl
sq-rep {M = M} (inj₂ refl) = lem (+ M)
  where
  lem : ∀ x → - x * - x ≡ x * x
  lem = solve-∀

cop-transport : ∀ {u v x y} → Coprime u v → u ≡ x → v ≡ y → Coprime x y
cop-transport (s , t , e) refl refl = s , t , e

------------------------------------------------------------------------
-- The classification

-- (m² − n²)² + (2mn)² = (m² + n²)²
pythagorean-converse : ∀ m n →
  (m * m + - (n * n)) * (m * m + - (n * n)) + (+ 2 * (m * n)) * (+ 2 * (m * n)) ≡ (m * m + n * n) * (m * m + n * n)
pythagorean-converse = solve-∀

pythagorean-classification : ∀ {a b} C → Odd a → Coprime a b → a * a + b * b ≡ + C * + C →
  Σ ℕ λ M → Σ ℤ λ n → Coprime (+ M) n
    × (a ≡ + M * + M + - (n * n))
    × (+ C ≡ + M * + M + n * n)
    × ((b ≡ + 2 * (+ M * n)) ⊎ (b ≡ - (+ 2 * (+ M * n))))
pythagorean-classification {a} {b} C oa cop e with parity-split {a} {b} {+ C} oa e
... | w , q , hb , hc = main
  where
  p = proj₁ oa
  ha = proj₂ oa
  u v : ℤ
  u = q + p + + 1
  v = q + - p
  hu : a ≡ u + - v
  hu = trans ha (lem p q)
    where
    lem : ∀ p q → + 2 * p + + 1 ≡ (q + p + + 1) + - (q + - p)
    lem = solve-∀
  hv : + C ≡ u + v
  hv = trans hc (lem p q)
    where
    lem : ∀ p q → + 2 * q + + 1 ≡ (q + p + + 1) + (q + - p)
    lem = solve-∀
  -- 4w² = (2q+1)² − (2p+1)² = 4uv
  uv : u * v ≡ w * w
  uv = sym (cancelZ 4≢0 (trans (step1 p w) (trans (cong (λ z → z + - ((+ 2 * p + + 1) * (+ 2 * p + + 1))) eq2) (step2 p q))))
    where
    step1 : ∀ p w → + 4 * (w * w) ≡ ((+ 2 * p + + 1) * (+ 2 * p + + 1) + (+ 2 * w) * (+ 2 * w)) + - ((+ 2 * p + + 1) * (+ 2 * p + + 1))
    step1 = solve-∀
    step2 : ∀ p q → (+ 2 * q + + 1) * (+ 2 * q + + 1) + - ((+ 2 * p + + 1) * (+ 2 * p + + 1)) ≡ + 4 * ((q + p + + 1) * (q + - p))
    step2 = solve-∀
    eq2 : (+ 2 * p + + 1) * (+ 2 * p + + 1) + (+ 2 * w) * (+ 2 * w) ≡ (+ 2 * q + + 1) * (+ 2 * q + + 1)
    eq2 = trans (sym (cong₂ (λ x y → x * x + y * y) ha hb)) (trans e (cong (λ x → x * x) hc))
  cop-uv′ : Coprime u v
  cop-uv′ = cop-uv (cop-hyp cop (sym e)) hu hv
  nn = nonneg-pair u v w C hv uv
  hm : Σ ℤ λ M₀ → u ≡ M₀ * M₀
  hm = coprime-square-nonneg {u} {v} {w} (proj₁ nn) cop-uv′ uv
  hn : Σ ℤ λ n → v ≡ n * n
  hn = coprime-square-nonneg {v} {u} {w} (proj₂ nn) (CP.coprime-sym cop-uv′) (trans (ZP.*-comm v u) uv)
  rm = rep-ℕ (proj₁ hm)
  M = proj₁ rm
  n = proj₁ hn
  hu′ : u ≡ + M * + M
  hu′ = trans (proj₂ hm) (sq-rep (proj₂ rm))
  hv′ : v ≡ n * n
  hv′ = proj₂ hn
  ww : w * w ≡ (+ M * n) * (+ M * n)
  ww = trans (sym uv) (trans (cong₂ _*_ hu′ hv′) (lem (+ M) n))
    where
    lem : ∀ x y → (x * x) * (y * y) ≡ (x * y) * (x * y)
    lem = solve-∀
  neg2 : ∀ x → + 2 * - x ≡ - (+ 2 * x)
  neg2 = solve-∀
  main : Σ ℕ λ M → Σ ℤ λ n → Coprime (+ M) n
    × (a ≡ + M * + M + - (n * n))
    × (+ C ≡ + M * + M + n * n)
    × ((b ≡ + 2 * (+ M * n)) ⊎ (b ≡ - (+ 2 * (+ M * n))))
  main = M , n , cop-root (cop-transport cop-uv′ hu′ hv′) ,
    trans hu (cong₂ (λ x y → x + - y) hu′ hv′) ,
    trans hv (cong₂ _+_ hu′ hv′) ,
    pm (sq-pm ww)
    where
    pm : (w ≡ + M * n) ⊎ (w ≡ - (+ M * n)) → (b ≡ + 2 * (+ M * n)) ⊎ (b ≡ - (+ 2 * (+ M * n)))
    pm (inj₁ r) = inj₁ (trans hb (cong (λ x → + 2 * x) r))
    pm (inj₂ r) = inj₂ (trans hb (trans (cong (λ x → + 2 * x) r) (neg2 (+ M * n))))
