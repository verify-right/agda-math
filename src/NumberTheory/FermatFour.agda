{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Fermat's Last Theorem for exponent 4
--
-- `fermat-42`:   x⁴ + y⁴ ≠ z²  for integers x, y ≠ 0.
-- `fermat-four`: x^(4(k+1)) + y^(4(k+1)) ≠ z^(4(k+1))  for x, y ≠ 0.
--
-- Proof: Fermat's infinite descent, with well-founded induction on |z|
-- (`Data.Nat.Induction.<-rec`); no minimal solution is formed.
--
--  1. (`reduce-coprime`) Divide by g = gcd(x, y).  Then g⁴ ∣ z², so g² ∣ z
--     (`NumberTheory.CoprimeSquare.square-divides`) and (x/g, y/g, z/g²)
--     is a solution with x/g, y/g coprime.
--  2. (`descent-step`) Let x⁴ + y⁴ = Z² with x, y coprime, x odd, y = 2k ≠ 0.
--     The triple (x², y², Z) is primitive
--     (`NumberTheory.PythagoreanTriple.pythagorean-classification`):
--         x² = M² − n²,  Z = M² + n²,  y² = ±2Mn,  M ⊥ n, M ≥ 0.
--     Then x² + n² = M² is primitive with x odd, so
--         x = R² − s², M = R² + s², n = ±2Rs,  R ⊥ s.
--     Hence k² = ±R·s·M with R, s, M = R² + s² pairwise coprime.  Put the
--     sign into s.  By `coprime-square`, R = ±p², s = ±q² and M = t²
--     (M ≥ 0), so p⁴ + q⁴ = R² + s² = t².  Moreover p, q ≠ 0 and
--     |t| ≤ t² = M ≤ M² < M² + n² = Z.
--  3. (`no-coprime-solution`) Not both x, y are odd (a sum of two odd squares
--     is 2 mod 4); not both are even (coprime).  Swap x, y if needed.
--  4. (`fermat-four`) (x^k)⁴ + (y^k)⁴ = (z^(2k))².
--
-- Counterpart of Mathlib `not_fermat_42` and `fermatLastTheoremFour`
-- (Mathlib/NumberTheory/FLT/Four.lean), mathlib4 revision
-- 35ec9f9683d3b0b7779e3c3cad1eee404e19498b.  Mathlib forms a minimal
-- solution (classical logic); here the induction hypothesis is applied to
-- the smaller solution directly.
------------------------------------------------------------------------
module NumberTheory.FermatFour where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_; +≤+)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (gcdZ; cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime; GCD)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Tactic.RingSolver as NS
open import NumberTheory.CoprimeSquare using (coprime-square; coprime-square-nonneg; square-divides; sq-nat)
open import NumberTheory.PythagoreanTriple

------------------------------------------------------------------------
-- Small lemmas

private
  Sq± : ℤ → ℤ → Set
  Sq± r d = (r ≡ d * d) ⊎ (r ≡ - (d * d))

  -- x ≠ 0 and x·y = 0 give y = 0.
  mul-nz : ∀ {x y} → x ≢ + 0 → x * y ≡ + 0 → y ≡ + 0
  mul-nz {x} {y} x≢0 e with ZP.i*j≡0⇒i≡0∨j≡0 x e
  ... | inj₁ x0 = ⊥-elim (x≢0 x0)
  ... | inj₂ y0 = y0

  sq-nz : ∀ {x} → x * x ≡ + 0 → x ≡ + 0
  sq-nz {x} e with ZP.i*j≡0⇒i≡0∨j≡0 x e
  ... | inj₁ x0 = x0
  ... | inj₂ x0 = x0

  odd-sq : ∀ {x} → Odd x → Odd (x * x)
  odd-sq {x} (p , h) = + 2 * (p * p) + + 2 * p ,
    trans (cong (λ z → z * z) h) (lem p)
    where
    lem : ∀ p → (+ 2 * p + + 1) * (+ 2 * p + + 1) ≡ + 2 * (+ 2 * (p * p) + + 2 * p) + + 1
    lem = solve-∀

  -- Squares of ± d²: the sign disappears.
  sq4 : ∀ {r d} → Sq± r d → r * r ≡ (d * d) * (d * d)
  sq4 (inj₁ refl) = refl
  sq4 {d = d} (inj₂ refl) = lem (d * d)
    where
    lem : ∀ x → - x * - x ≡ x * x
    lem = solve-∀

  sq-zero : ∀ {r d} → Sq± r d → d ≡ + 0 → r ≡ + 0
  sq-zero (inj₁ refl) refl = refl
  sq-zero (inj₂ refl) refl = refl

  -- Coprime (p², q²) from Coprime (±p², ±q²).
  cop-sq-pm : ∀ {r s p q} → Sq± r p → Sq± s q → Coprime r s → Coprime (p * p) (q * q)
  cop-sq-pm (inj₁ refl) (inj₁ refl) c = c
  cop-sq-pm (inj₁ refl) (inj₂ refl) (s , t , e) = s , - t , trans (lem s t _ _) e
    where
    lem : ∀ s t x y → s * x + - t * y ≡ s * x + t * - y
    lem = solve-∀
  cop-sq-pm (inj₂ refl) (inj₁ refl) (s , t , e) = - s , t , trans (lem s t _ _) e
    where
    lem : ∀ s t x y → - s * x + t * y ≡ s * - x + t * y
    lem = solve-∀
  cop-sq-pm (inj₂ refl) (inj₂ refl) (s , t , e) = - s , - t , trans (lem s t _ _) e
    where
    lem : ∀ s t x y → - s * x + - t * y ≡ s * - x + t * - y
    lem = solve-∀

  -- Coprime x (x·x + z) from Coprime x z.
  cop-add : ∀ {x z} → Coprime x z → Coprime x (x * x + z)
  cop-add {x} {z} (s , t , e) = s + - (t * x) , t , trans (lem s t x z) e
    where
    lem : ∀ s t x z → (s + - (t * x)) * x + t * (x * x + z) ≡ s * x + t * z
    lem = solve-∀

  -- Coprime (A + B) B gives Coprime A B.
  cop-shift : ∀ {A B} → Coprime (A + B) B → Coprime A B
  cop-shift {A} {B} (s , t , e) = s , s + t , trans (lem s t A B) e
    where
    lem : ∀ s t A B → s * A + (s + t) * B ≡ s * (A + B) + t * B
    lem = solve-∀

  cop-neg-right : ∀ {x y} → Coprime x y → Coprime x (- y)
  cop-neg-right {x} {y} (s , t , e) = s , - t , trans (lem s t x y) e
    where
    lem : ∀ s t x y → s * x + - t * - y ≡ s * x + t * y
    lem = solve-∀

private
  4≢0 : ¬ (+ 4 ≡ + 0)
  4≢0 ()

  -- ℕ inequality of the descent: T ≤ T² = M ≤ M² < M² + N² = Z.
  bound : ∀ T M N Z → M ≡ T ℕ.* T → Z ≡ M ℕ.* M ℕ.+ N ℕ.* N → ¬ (M ≡ 0) → ¬ (N ≡ 0) → T < Z
  bound T zero N Z hM hZ M≢0 N≢0 = ⊥-elim (M≢0 refl)
  bound zero (suc M) N Z () hZ M≢0 N≢0
  bound (suc T) (suc M) zero Z hM hZ M≢0 N≢0 = ⊥-elim (N≢0 refl)
  bound (suc T) (suc M) (suc N) Z hM hZ M≢0 N≢0 =
    P.subst (suc T <_) (sym hZ) (NP.≤-<-trans (NP.≤-trans T≤M (NP.m≤m*n (suc M) (suc M))) (NP.m<m+n (suc M ℕ.* suc M) (ℕ.s≤s ℕ.z≤n)))
    where
    T≤M : suc T ≤ suc M
    T≤M = P.subst (suc T ≤_) (sym hM) (NP.m≤m*n (suc T) (suc T))

  -- 4k² = y² for y = 2k.
  kk4 : ∀ {y k} → y ≡ + 2 * k → + 4 * (k * k) ≡ y * y
  kk4 {y} {k} h = trans (lem k) (sym (cong (λ z → z * z) h))
    where
    lem : ∀ k → + 4 * (k * k) ≡ (+ 2 * k) * (+ 2 * k)
    lem = solve-∀

  -- y = 2k, y² = ±2mn, n = ±2rs give k² = r·(s′·m) with s′ = ±s.
  sign-norm : ∀ {y k m n r s} → y ≡ + 2 * k →
    (y * y ≡ + 2 * (m * n)) ⊎ (y * y ≡ - (+ 2 * (m * n))) →
    (n ≡ + 2 * (r * s)) ⊎ (n ≡ - (+ 2 * (r * s))) →
    Σ ℤ λ s′ → ((s′ ≡ s) ⊎ (s′ ≡ - s)) × (k * k ≡ r * (s′ * m))
  sign-norm {y} {k} {m} {n} {r} {s} hy (inj₁ yy) (inj₁ hn) = s , inj₁ refl ,
    cancelZ 4≢0 (trans (kk4 hy) (trans yy (trans (cong (λ z → + 2 * (m * z)) hn) (lem m r s))))
    where
    lem : ∀ m r s → + 2 * (m * (+ 2 * (r * s))) ≡ + 4 * (r * (s * m))
    lem = solve-∀
  sign-norm {y} {k} {m} {n} {r} {s} hy (inj₁ yy) (inj₂ hn) = - s , inj₂ refl ,
    cancelZ 4≢0 (trans (kk4 hy) (trans yy (trans (cong (λ z → + 2 * (m * z)) hn) (lem m r s))))
    where
    lem : ∀ m r s → + 2 * (m * - (+ 2 * (r * s))) ≡ + 4 * (r * (- s * m))
    lem = solve-∀
  sign-norm {y} {k} {m} {n} {r} {s} hy (inj₂ yy) (inj₁ hn) = - s , inj₂ refl ,
    cancelZ 4≢0 (trans (kk4 hy) (trans yy (trans (cong (λ z → - (+ 2 * (m * z))) hn) (lem m r s))))
    where
    lem : ∀ m r s → - (+ 2 * (m * (+ 2 * (r * s)))) ≡ + 4 * (r * (- s * m))
    lem = solve-∀
  sign-norm {y} {k} {m} {n} {r} {s} hy (inj₂ yy) (inj₂ hn) = s , inj₁ refl ,
    cancelZ 4≢0 (trans (kk4 hy) (trans yy (trans (cong (λ z → - (+ 2 * (m * z))) hn) (lem m r s))))
    where
    lem : ∀ m r s → - (+ 2 * (m * - (+ 2 * (r * s)))) ≡ + 4 * (r * (s * m))
    lem = solve-∀

private
  sq-ex : ∀ {r} → (Σ ℤ λ d → r ≡ d * d) ⊎ (Σ ℤ λ d → r ≡ - (d * d)) → Σ ℤ λ d → Sq± r d
  sq-ex (inj₁ (d , e)) = d , inj₁ e
  sq-ex (inj₂ (d , e)) = d , inj₂ e

  -- y² = ±2X with y ≠ 0 forces X ≠ 0.
  yy-nz : ∀ {y X} → y ≢ + 0 → (y * y ≡ + 2 * X) ⊎ (y * y ≡ - (+ 2 * X)) → X ≢ + 0
  yy-nz y≢0 (inj₁ e) X0 = y≢0 (sq-nz (trans e (trans (cong (λ z → + 2 * z) X0) refl)))
  yy-nz y≢0 (inj₂ e) X0 = y≢0 (sq-nz (trans e (trans (cong (λ z → - (+ 2 * z)) X0) refl)))

  -- A factor of a nonzero k² is nonzero.
  factor-nz : ∀ {k r X} → k ≢ + 0 → k * k ≡ r * X → r ≢ + 0
  factor-nz k≢0 e r0 = k≢0 (sq-nz (trans e (trans (cong (λ z → z * _) r0) refl)))

  factor-nz′ : ∀ {k r s m} → k ≢ + 0 → k * k ≡ r * (s * m) → s ≢ + 0
  factor-nz′ {k} {r} {s} {m} k≢0 e s0 = k≢0 (sq-nz (trans e (trans (cong (λ z → r * (z * m)) s0) (trans (cong (r *_) (ZP.*-zeroˡ m)) (ZP.*-zeroʳ r)))))

------------------------------------------------------------------------
-- Three pairwise coprime factors of a square

private
  YYform : ℤ → ℤ → Set
  YYform y X = (y * y ≡ + 2 * X) ⊎ (y * y ≡ - (+ 2 * X))

  comm3 : ∀ a b c → a * (b * c) ≡ b * (a * c)
  comm3 = solve-∀

  rot3 : ∀ a b c → a * (b * c) ≡ b * (c * a)
  rot3 = solve-∀

-- r·(s·Q) = k², r ⊥ s, Q = r² + s² ≥ 0 give r = ±p², s = ±q², Q = t².
three-squares : ∀ {r s Q k} → Coprime r s → Q ≡ r * r + s * s → + 0 ℤ.≤ Q → k * k ≡ r * (s * Q) →
  Σ ℤ λ p → Σ ℤ λ q → Σ ℤ λ t → Sq± r p × Sq± s q × (Q ≡ t * t)
three-squares {r} {s} {Q} {k} cRs hQ 0≤Q kk = go
  where
  cRQ : Coprime r Q
  cRQ = cop-transport (cop-add {r} {s * s} (CP.coprime-* {r} {s} {s} cRs cRs)) refl (sym hQ)
  cSQ : Coprime s Q
  cSQ = cop-transport (cop-add {s} {r * r} (CP.coprime-* {s} {r} {r} (CP.coprime-sym cRs) (CP.coprime-sym cRs))) refl
          (sym (trans hQ (ZP.+-comm (r * r) (s * s))))
  er : Σ ℤ λ p → Sq± r p
  er = sq-ex (coprime-square {r} {s * Q} {k} (CP.coprime-* {r} {s} {Q} cRs cRQ) (sym kk))
  es : Σ ℤ λ q → Sq± s q
  es = sq-ex (coprime-square {s} {r * Q} {k} (CP.coprime-* {s} {r} {Q} (CP.coprime-sym cRs) cSQ) (trans (comm3 s r Q) (sym kk)))
  et : Σ ℤ λ t → Q ≡ t * t
  et = coprime-square-nonneg {Q} {r * s} {k} 0≤Q
         (CP.coprime-* {Q} {r} {s} (CP.coprime-sym cRQ) (CP.coprime-sym cSQ)) (trans (rot3 Q r s) (sym kk))
  go : Σ ℤ λ p → Σ ℤ λ q → Σ ℤ λ t → Sq± r p × Sq± s q × (Q ≡ t * t)
  go = proj₁ er , proj₁ es , proj₁ et , proj₂ er , proj₂ es , proj₂ et

------------------------------------------------------------------------
-- Second Pythagorean triple: x² + n² = M²

private
  sq-sign : ∀ {a b} → (a ≡ b) ⊎ (a ≡ - b) → a * a ≡ b * b
  sq-sign (inj₁ refl) = refl
  sq-sign {b = b} (inj₂ refl) = lem b
    where
    lem : ∀ b → - b * - b ≡ b * b
    lem = solve-∀

  cop-sign : ∀ {a b c} → (c ≡ b) ⊎ (c ≡ - b) → Coprime a b → Coprime a c
  cop-sign (inj₁ refl) cop = cop
  cop-sign (inj₂ refl) cop = cop-neg-right cop

SecondData : ℤ → ℤ → ℕ → Set
SecondData k y M = Σ ℕ λ R → Σ ℤ λ s → Coprime (+ R) s × (+ M ≡ + R * + R + s * s) × (k * k ≡ + R * (s * + M))

second-aux : ∀ {y k n M} → y ≡ + 2 * k → YYform y (+ M * n) →
  (Σ ℕ λ R → Σ ℤ λ s0 → Coprime (+ R) s0 × (+ M ≡ + R * + R + s0 * s0)
     × ((n ≡ + 2 * (+ R * s0)) ⊎ (n ≡ - (+ 2 * (+ R * s0))))) → SecondData k y M
second-aux {y} {k} {n} {M} hy hyy (R , s0 , cop , hM , hn) with sign-norm {y} {k} {+ M} {n} {+ R} {s0} hy hyy hn
... | s1 , hs1 , kk = R , s1 , cop-sign hs1 cop , trans hM (cong (λ z → + R * + R + z) (sym (sq-sign hs1))) , kk

second-triple : ∀ {x y k n M} → Odd x → y ≡ + 2 * k → Coprime x n → x * x + n * n ≡ + M * + M →
  YYform y (+ M * n) → SecondData k y M
second-triple {x} {y} {k} {n} {M} ox hy copxn xx hyy =
  second-aux {y} {k} {n} {M} hy hyy (reshape (pythagorean-classification {x} {n} M ox copxn xx))
  where
  reshape : (Σ ℕ λ R → Σ ℤ λ s → Coprime (+ R) s × (x ≡ + R * + R + - (s * s)) × (+ M ≡ + R * + R + s * s)
     × ((n ≡ + 2 * (+ R * s)) ⊎ (n ≡ - (+ 2 * (+ R * s))))) →
     (Σ ℕ λ R → Σ ℤ λ s0 → Coprime (+ R) s0 × (+ M ≡ + R * + R + s0 * s0)
     × ((n ≡ + 2 * (+ R * s0)) ⊎ (n ≡ - (+ 2 * (+ R * s0)))))
  reshape (R , s , c , _ , hM , hn) = R , s , c , hM , hn

------------------------------------------------------------------------
-- The descent step

Descent : ℕ → Set
Descent Z = Σ ℤ λ p → Σ ℤ λ q → Σ ℕ λ T → Coprime p q × p ≢ + 0 × q ≢ + 0
  × ((p * p) * (p * p) + (q * q) * (q * q) ≡ + T * + T) × (T < Z)

descent-fin : ∀ {y k n M Z} → y ≢ + 0 → y ≡ + 2 * k → YYform y (+ M * n) →
  + Z ≡ + M * + M + n * n → SecondData k y M → Descent Z
descent-fin {y} {k} {n} {M} {Z} y≢0 hy hyy hZ (R , s , cRs , hQ , kk) =
  fin (three-squares {+ R} {s} {+ M} {k} cRs hQ (+≤+ ℕ.z≤n) kk)
  where
  k≢0 : k ≢ + 0
  k≢0 k0 = y≢0 (trans hy (trans (cong (λ z → + 2 * z) k0) refl))
  X≢0 : + M * n ≢ + 0
  X≢0 = yy-nz y≢0 hyy
  M≢0 : + M ≢ + 0
  M≢0 M0 = X≢0 (trans (cong (λ z → z * n) M0) (ZP.*-zeroˡ n))
  n≢0 : n ≢ + 0
  n≢0 n0 = X≢0 (trans (cong (λ z → + M * z) n0) (ZP.*-zeroʳ (+ M)))
  R≢0 : + R ≢ + 0
  R≢0 = factor-nz {k} {+ R} {s * + M} k≢0 kk
  s≢0 : s ≢ + 0
  s≢0 = factor-nz′ {k} {+ R} {s} {+ M} k≢0 kk
  hZℕ : Z ≡ M ℕ.* M ℕ.+ ∣ n ∣ ℕ.* ∣ n ∣
  hZℕ = cong ∣_∣ (trans hZ (trans (cong₂ _+_ (sym (ZP.pos-* M M)) (sq-nat n)) (sym (ZP.pos-+ (M ℕ.* M) (∣ n ∣ ℕ.* ∣ n ∣)))))
  fin : (Σ ℤ λ p → Σ ℤ λ q → Σ ℤ λ t → Sq± (+ R) p × Sq± s q × (+ M ≡ t * t)) → Descent Z
  fin (p , q , t , rsq , ssq , tsq) with rep-ℕ t
  ... | T , ht = p , q , T , cop-root {p} {q} (cop-sq-pm {+ R} {s} {p} {q} rsq ssq cRs) ,
    (λ p0 → R≢0 (sq-zero {+ R} {p} rsq p0)) , (λ q0 → s≢0 (sq-zero {s} {q} ssq q0)) ,
    trans (cong₂ _+_ (sym (sq4 {+ R} {p} rsq)) (sym (sq4 {s} {q} ssq))) (trans (sym hQ) (trans tsq (sq-rep ht))) ,
    bound T M (∣ n ∣) Z (cong ∣_∣ (trans (trans tsq (sq-rep ht)) (sym (ZP.pos-* T T)))) hZℕ
      (λ M0 → M≢0 (cong +_ M0)) (λ N0 → n≢0 (ZP.∣i∣≡0⇒i≡0 N0))

descent-aux : ∀ {x y k Z} → Odd x → y ≡ + 2 * k → Coprime x y → y ≢ + 0 →
  (Σ ℕ λ M → Σ ℤ λ n → Coprime (+ M) n × (x * x ≡ + M * + M + - (n * n)) × (+ Z ≡ + M * + M + n * n) × YYform (y) (+ M * n)) →
  Descent Z
descent-aux {x} {y} {k} {Z} ox hy cop y≢0 (M , n , copMn , hx , hZ , hyy) =
  descent-fin {y} {k} {n} {M} {Z} y≢0 hy hyy hZ (second-triple {x} {y} {k} {n} {M} ox hy copxn xx hyy)
  where
  xx : x * x + n * n ≡ + M * + M
  xx = trans (cong (λ z → z + n * n) hx) (lem (+ M * + M) (n * n))
    where
    lem : ∀ A B → (A + - B) + B ≡ A
    lem = solve-∀
  copxn : Coprime x n
  copxn = cop-root (cop-shift {x * x} {n * n} (cop-transport (cop-sq copMn) (sym xx) refl))

descent-step : ∀ {x y k} Z → Odd x → y ≡ + 2 * k → Coprime x y → y ≢ + 0 →
  (x * x) * (x * x) + (y * y) * (y * y) ≡ + Z * + Z → Descent Z
descent-step {x} {y} {k} Z ox hy cop y≢0 e = descent-aux {x} {y} {k} {Z} ox hy cop y≢0 cl
  where
  cl : Σ ℕ λ M → Σ ℤ λ n → Coprime (+ M) n × (x * x ≡ + M * + M + - (n * n)) × (+ Z ≡ + M * + M + n * n) × YYform y (+ M * n)
  cl = reshape (pythagorean-classification {x * x} {y * y} Z (odd-sq ox) (cop-sq cop) e)
    where
    reshape : (Σ ℕ λ M → Σ ℤ λ n → Coprime (+ M) n × (x * x ≡ + M * + M + - (n * n)) × (+ Z ≡ + M * + M + n * n)
      × ((y * y ≡ + 2 * (+ M * n)) ⊎ (y * y ≡ - (+ 2 * (+ M * n))))) →
      Σ ℕ λ M → Σ ℤ λ n → Coprime (+ M) n × (x * x ≡ + M * + M + - (n * n)) × (+ Z ≡ + M * + M + n * n) × YYform y (+ M * n)
    reshape r = r

------------------------------------------------------------------------
-- Coprime solutions: induction on |z|

private
  Sol : ℕ → Set
  Sol Z = ∀ x y → Coprime x y → x ≢ + 0 → y ≢ + 0 → (x * x) * (x * x) + (y * y) * (y * y) ≡ + Z * + Z → ⊥

  both-even : ∀ {x y} → Even x → Even y → Coprime x y → ⊥
  both-even {x} {y} (a , hx) (b , hy) (s , t , st) = no-half (s * a + t * b) (trans (lem s t a b) (trans (sym (cong₂ (λ u v → s * u + t * v) hx hy)) st))
    where
    lem : ∀ s t a b → + 2 * (s * a + t * b) ≡ s * (+ 2 * a) + t * (+ 2 * b)
    lem = solve-∀

  Cases : ℕ → Set
  Cases Z = ∀ x y → Coprime x y → x ≢ + 0 → y ≢ + 0 → (x * x) * (x * x) + (y * y) * (y * y) ≡ + Z * + Z →
    (Even x ⊎ Odd x) → (Even y ⊎ Odd y) → (∀ {T} → T < Z → Sol T) → ⊥

  cases : ∀ Z → Cases Z
  cases Z x y cop x≢0 y≢0 e (inj₁ ex) (inj₁ ey) ih = both-even ex ey cop
  cases Z x y cop x≢0 y≢0 e (inj₂ ox) (inj₂ oy) ih = not-both-odd {x * x} {y * y} {+ Z} (odd-sq ox) (odd-sq oy) e
  cases Z x y cop x≢0 y≢0 e (inj₂ ox) (inj₁ (k , hy)) ih = use (descent-step {x} {y} {k} Z ox hy cop y≢0 e)
    where
    use : Descent Z → ⊥
    use (p , q , T , c , p≢0 , q≢0 , eq , lt) = ih lt p q c p≢0 q≢0 eq
  cases Z x y cop x≢0 y≢0 e (inj₁ (k , hx)) (inj₂ oy) ih =
    use (descent-step {y} {x} {k} Z oy hx (CP.coprime-sym cop) x≢0 (trans (ZP.+-comm ((y * y) * (y * y)) ((x * x) * (x * x))) e))
    where
    use : Descent Z → ⊥
    use (p , q , T , c , p≢0 , q≢0 , eq , lt) = ih lt p q c p≢0 q≢0 eq

  step : ∀ Z → (∀ {T} → T < Z → Sol T) → Sol Z
  step Z ih x y cop x≢0 y≢0 e = cases Z x y cop x≢0 y≢0 e (parity x) (parity y) ih

no-coprime-solution : ∀ Z x y → Coprime x y → x ≢ + 0 → y ≢ + 0 →
  (x * x) * (x * x) + (y * y) * (y * y) ≡ + Z * + Z → ⊥
no-coprime-solution = <-rec Sol step

------------------------------------------------------------------------
-- Reduction to coprime x, y

private
  scale4 : ∀ g a b → ((g * a) * (g * a)) * ((g * a) * (g * a)) + ((g * b) * (g * b)) * ((g * b) * (g * b))
    ≡ ((g * g) * (g * g)) * ((a * a) * (a * a) + (b * b) * (b * b))
  scale4 = solve-∀

  g4 : ∀ g K → ((g * g) * (g * g)) * K ≡ g * (g * (g * (g * K)))
  g4 = solve-∀

  zw : ∀ g w → ((g * g) * w) * ((g * g) * w) ≡ ((g * g) * (g * g)) * (w * w)
  zw = solve-∀

  cancel4 : ∀ {g X Y} → g ≢ + 0 → g * (g * (g * (g * X))) ≡ g * (g * (g * (g * Y))) → X ≡ Y
  cancel4 g≢0 e = cancelZ g≢0 (cancelZ g≢0 (cancelZ g≢0 (cancelZ g≢0 e)))

  reduce : ∀ {x y z} → GCD x y → x ≢ + 0 → y ≢ + 0 → (x * x) * (x * x) + (y * y) * (y * y) ≡ z * z → ⊥
  reduce {x} {y} {z} G x≢0 y≢0 e with GCD.g G ZP.≟ + 0
  ... | yes g0 = x≢0 (trans (GCD.a≈ G) (trans (cong (λ u → u * GCD.a₁ G) g0) (ZP.*-zeroˡ (GCD.a₁ G))))
  ... | no g≢0 = go (square-divides {g * g} {z} {K} zz)
    where
    g = GCD.g G
    a = GCD.a₁ G
    b = GCD.b₁ G
    K = (a * a) * (a * a) + (b * b) * (b * b)
    e′ : z * z ≡ ((g * g) * (g * g)) * K
    e′ = trans (sym e) (trans (cong₂ (λ u v → (u * u) * (u * u) + (v * v) * (v * v)) (GCD.a≈ G) (GCD.b≈ G)) (scale4 g a b))
    zz : z * z ≡ ((g * g) * (g * g)) * K
    zz = e′
    a≢0 : a ≢ + 0
    a≢0 a0 = x≢0 (trans (GCD.a≈ G) (trans (cong (g *_) a0) (ZP.*-zeroʳ g)))
    b≢0 : b ≢ + 0
    b≢0 b0 = y≢0 (trans (GCD.b≈ G) (trans (cong (g *_) b0) (ZP.*-zeroʳ g)))
    go : (Σ ℤ λ w → z ≡ (g * g) * w) → ⊥
    go (w , hz) = fin (rep-ℕ w)
      where
      Kw : K ≡ w * w
      Kw = cancel4 {g} g≢0 (trans (sym (g4 g K)) (trans (sym e′) (trans (cong (λ u → u * u) hz) (trans (zw g w) (g4 g (w * w))))))
      fin : (Σ ℕ λ W → (w ≡ + W) ⊎ (w ≡ - (+ W))) → ⊥
      fin (W , hW) = no-coprime-solution W a b (GCD.s G , GCD.t G , GCD.unit G) a≢0 b≢0 (trans Kw (sq-rep hW))

------------------------------------------------------------------------
-- Main theorems

fermat-42-sq : ∀ x y z → x ≢ + 0 → y ≢ + 0 → (x * x) * (x * x) + (y * y) * (y * y) ≢ z * z
fermat-42-sq x y z x≢0 y≢0 e = reduce {x} {y} {z} (gcdZ x y) x≢0 y≢0 e

private
  pow4 : ∀ x → CP.pow x 4 ≡ (x * x) * (x * x)
  pow4 x = lem x
    where
    lem : ∀ x → x * (x * (x * (x * + 1))) ≡ (x * x) * (x * x)
    lem = solve-∀

  pow2 : ∀ x → CP.pow x 2 ≡ x * x
  pow2 x = lem x
    where
    lem : ∀ x → x * (x * + 1) ≡ x * x
    lem = solve-∀

-- x⁴ + y⁴ ≠ z² for nonzero integers x, y.
fermat-42 : ∀ x y z → x ≢ + 0 → y ≢ + 0 → CP.pow x 4 + CP.pow y 4 ≢ CP.pow z 2
fermat-42 x y z x≢0 y≢0 e =
  fermat-42-sq x y z x≢0 y≢0 (trans (cong₂ _+_ (sym (pow4 x)) (sym (pow4 y))) (trans e (pow2 z)))

private
  pow-mul : ∀ x a b → CP.pow x (a ℕ.* b) ≡ CP.pow (CP.pow x a) b
  pow-mul x a zero = cong (CP.pow x) (NP.*-zeroʳ a)
  pow-mul x a (suc b) = trans (cong (CP.pow x) (NP.*-suc a b)) (trans (CP.pow-+ x a (a ℕ.* b)) (cong (CP.pow x a *_) (pow-mul x a b)))

  pow-nz : ∀ {x} n → x ≢ + 0 → CP.pow x n ≢ + 0
  pow-nz zero x≢0 ()
  pow-nz {x} (suc n) x≢0 e with ZP.i*j≡0⇒i≡0∨j≡0 x e
  ... | inj₁ x0 = x≢0 x0
  ... | inj₂ p0 = pow-nz n x≢0 p0

  exps : ∀ m → 4 ℕ.* m ≡ (2 ℕ.* m) ℕ.* 2
  exps = NS.solve-∀

-- x^(4(k+1)) + y^(4(k+1)) ≠ z^(4(k+1)) for nonzero integers x, y.
fermat-four : ∀ k x y z → x ≢ + 0 → y ≢ + 0 →
  CP.pow x (4 ℕ.* suc k) + CP.pow y (4 ℕ.* suc k) ≢ CP.pow z (4 ℕ.* suc k)
fermat-four k x y z x≢0 y≢0 e =
  fermat-42 (CP.pow x m) (CP.pow y m) (CP.pow z (2 ℕ.* m)) (pow-nz m x≢0) (pow-nz m y≢0)
    (trans (cong₂ _+_ (sym (hp x)) (sym (hp y))) (trans e (trans (cong (CP.pow z) (exps m)) (pow-mul z (2 ℕ.* m) 2))))
  where
  m = suc k
  hp : ∀ x → CP.pow x (4 ℕ.* m) ≡ CP.pow (CP.pow x m) 4
  hp x = trans (cong (CP.pow x) (NP.*-comm 4 m)) (pow-mul x m 4)
