{-# OPTIONS --safe --without-K #-}
-- Fifth roots in ℤ[φ] (φ² = φ + 1), the extraction step of the descent for
-- Fermat's equation x⁵ + y⁵ = z⁵.
--
-- Let x = u + vφ ∈ ℤ[φ] with N x = s⁵, 5 ∣ v and 5v coprime to N x in ℤ
-- (p·5v + q·N x = 1). Then x = y⁵ for some y ∈ ℤ[φ] (`extract`).
-- Proof.
-- 1. With δ = 2φ − 1 we have δ² = 5 and x − x̄ = v·δ, so 5v = δ(x − x̄).
--    Hence x·(pδ + q·x̄) + x̄·(−pδ) = p·5v + q·N x = 1: x and x̄ are coprime
--    in ℤ[φ] (`conjugates`).
-- 2. x·x̄ = N x = s⁵. `Algebra.CoprimePower.coprime-power`, with the gcd of
--    `Algebra.GoldenEuclid.golden-gcd`, gives x = y⁵·η for a unit η.
-- 3. 5 ∣ im η. Indeed x·conj(y⁵) = N(y⁵)·η. The coefficient im(y⁵) = 5v′·Q y
--    is divisible by 5 (`NumberTheory.GoldenFifthPowerIdentities.im-pow5`), and
--    so is im x, hence 5 ∣ im(x·conj(y⁵)) = N(y⁵)·im η. Since N(y⁵) divides
--    N x, it is coprime to 5, so 5 ∣ im η.
-- 4. N η = ±1, so `Algebra.GoldenUnitRoot.unit-root` gives η = r⁵ and
--    x = (y·r)⁵.
-- Powers are `Algebra.CoprimePower.pow` of the ring ℤ[φ] (resp. ℤ).
--
-- This is the lemmas `conjugates` and `extract` of `GoldenFive.lean` (FLT
-- Short project, Lean 4 / Mathlib, `FermatGap.Golden`). In Lean, coprimality
-- of x and x̄ goes through common divisors; the Bézout certificate above is
-- explicit. We have not compiled the Lean file.
module NumberTheory.GoldenFifthPower where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; _-_; -_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Properties as NP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.GoldenInteger using (G; _⊗_; _⊕_; 𝟘; 𝟙; ring; pair)
open import Algebra.GoldenEuclid using (N; conj; N-mul; norm-nonzero; golden-gcd)
import Algebra.GoldenUnitRoot as UR
import Algebra.CoprimePower ring as CPG
import Algebra.CoprimePower ZP.+-*-commutativeRing as CPZ
open import Ring.IntegerSolver ring using (solve; _:=_; _:*_)
open import NumberTheory.GoldenFifthPowerIdentities using (im-pow5; Q)
open import Algebra.CoprimePowerInteger using (cancelZ)

private module R = CommutativeRing ring

------------------------------------------------------------------------
-- Integers inside ℤ[φ]

ι : ℤ → G
ι n = n , + 0

private
  ι-mul₀ : ∀ a b → a * b ≡ a * b + + 0 * + 0
  ι-mul₀ = solve-∀
  ι-mul₁ : ∀ a b → + 0 ≡ a * + 0 + + 0 * b + + 0 * + 0
  ι-mul₁ = solve-∀

  ι-mul : ∀ a b → ι (a * b) ≡ ι a ⊗ ι b
  ι-mul a b = pair (ι-mul₀ a b) (ι-mul₁ a b)

-- ι commutes with powers.
ι-pow : ∀ n s → ι (CPZ.pow s n) ≡ CPG.pow (ι s) n
ι-pow zero s = refl
ι-pow (suc n) s = trans (ι-mul s (CPZ.pow s n)) (cong (ι s ⊗_) (ι-pow n s))

-- `Algebra.GoldenUnitRoot.pow` is left-nested; it agrees with `CPG.pow`.
pow-agree : ∀ n z → UR.pow n z ≡ CPG.pow z n
pow-agree zero z = refl
pow-agree (suc n) z = trans (cong (_⊗ z) (pow-agree n z)) (R.*-comm (CPG.pow z n) z)

------------------------------------------------------------------------
-- x · x̄ = N x, and cancellation in ℤ[φ]

private
  conj-prod₀ : ∀ u v → u * (u + v) + v * (- v) ≡ u * u + u * v - v * v
  conj-prod₀ = solve-∀
  conj-prod₁ : ∀ u v → u * (- v) + v * (u + v) + v * (- v) ≡ + 0
  conj-prod₁ = solve-∀

conj-prod : ∀ x → x ⊗ conj x ≡ ι (N x)
conj-prod (u , v) = pair (conj-prod₀ u v) (conj-prod₁ u v)

private
  mulι₀ : ∀ n a b → n * a + + 0 * b ≡ n * a
  mulι₀ = solve-∀
  mulι₁ : ∀ n a b → n * b + + 0 * a + + 0 * b ≡ n * b
  mulι₁ = solve-∀

mulι : ∀ n a b → ι n ⊗ (a , b) ≡ (n * a , n * b)
mulι n a b = pair (mulι₀ n a b) (mulι₁ n a b)

private
  cancel-aux : ∀ g x → conj g ⊗ (g ⊗ x) ≡ ι (N g) ⊗ x
  cancel-aux g x = trans
    (solve 3 (λ c g x → c :* (g :* x) := (g :* c) :* x) refl (conj g) g x)
    (cong (_⊗ x) (conj-prod g))

-- ℤ[φ] has no zero divisors: g·x = g·y and g ≠ 0 give x = y.
cancelG : ∀ {g x y} → ¬ g ≡ 𝟘 → g ⊗ x ≡ g ⊗ y → x ≡ y
cancelG {g} {a , b} {a′ , b′} g≢0 e = pair (cancelZ nz (cong proj₁ e′)) (cancelZ nz (cong proj₂ e′))
  where
  nz : ¬ N g ≡ + 0
  nz = norm-nonzero g g≢0
  e″ : ι (N g) ⊗ (a , b) ≡ ι (N g) ⊗ (a′ , b′)
  e″ = trans (sym (cancel-aux g (a , b))) (trans (cong (conj g ⊗_) e) (cancel-aux g (a′ , b′)))
  e′ : (N g * a , N g * b) ≡ (N g * a′ , N g * b′)
  e′ = trans (sym (mulι (N g) a b)) (trans e″ (mulι (N g) a′ b′))

zero? : ∀ x → Dec (x ≡ 𝟘)
zero? x = ≡-dec ZP._≟_ ZP._≟_ x 𝟘

------------------------------------------------------------------------
-- x and x̄ are coprime when 5·im x is coprime to N x

private
  -- (s, t) = (pδ + q·x̄, −pδ), δ = 2φ − 1, for x = u + vφ.
  cert₀ : ∀ u v p q → (((- p) + q * (u + v)) * u + (((+ 2) * p) + q * (- v)) * v) + (p * (u + v) + (- ((+ 2) * p)) * (- v))
                      ≡ p * ((+ 5) * v) + q * (u * u + u * v - v * v)
  cert₀ = solve-∀
  cert₁ : ∀ u v p q → ((((- p) + q * (u + v)) * v + (((+ 2) * p) + q * (- v)) * u + (((+ 2) * p) + q * (- v)) * v)
                       + (p * (- v) + (- ((+ 2) * p)) * (u + v) + (- ((+ 2) * p)) * (- v))) ≡ + 0
  cert₁ = solve-∀

-- p·5v + q·N x = 1 implies that x and x̄ are coprime in ℤ[φ].
conjugates : ∀ x → CPZ.Coprime ((+ 5) * proj₂ x) (N x) → CPG.Coprime x (conj x)
conjugates (u , v) (p , q , e) =
  ((- p) + q * (u + v) , ((+ 2) * p) + q * (- v)) , (p , - ((+ 2) * p)) ,
  pair (trans (cert₀ u v p q) e) (cert₁ u v p q)

------------------------------------------------------------------------
-- Units of ℤ[φ] have norm ±1

private
  unit-int : ∀ m k → m * k ≡ + 1 → m ≡ + 1 ⊎ m ≡ -[1+ 0 ]
  unit-int m k e = go m (NP.m*n≡1⇒m≡1 ∣ m ∣ ∣ k ∣ (trans (sym (ZP.abs-* m k)) (cong ∣_∣ e)))
    where
    go : ∀ m → ∣ m ∣ ≡ 1 → m ≡ + 1 ⊎ m ≡ -[1+ 0 ]
    go (+ .1) refl = inj₁ refl
    go -[1+ .0 ] refl = inj₂ refl

unit-norm : ∀ η → CPG.Unit η → UR.UnitNorm η
unit-norm η u = unit-int (N η) (N inv) (trans (sym (N-mul η inv)) (cong N inv-η))
  where
  open CPG.Unit u

------------------------------------------------------------------------
-- Divisibility by 5

private
  div-raw₀ : ∀ s t m f → (s * (+ 5) + t * m) * f ≡ (+ 5) * (s * f) + t * (f * m)
  div-raw₀ = solve-∀
  div-raw₁ : ∀ s t f j → (+ 5) * (s * f) + t * ((+ 5) * j) ≡ (+ 5) * (s * f + t * j)
  div-raw₁ = solve-∀

-- m coprime to 5 and 5 ∣ f·m give 5 ∣ f.
div5 : ∀ s t m f j → s * (+ 5) + t * m ≡ + 1 → f * m ≡ (+ 5) * j → f ≡ (+ 5) * (s * f + t * j)
div5 s t m f j c e = trans (sym (ZP.*-identityˡ f)) (trans (cong (_* f) (sym c))
  (trans (div-raw₀ s t m f) (trans (cong (λ z → (+ 5) * (s * f) + t * z) e) (div-raw₁ s t f j))))

private
  -- 5 ∣ e and 5 ∣ b give 5 ∣ im (x · conj w), for x = c + eφ, w = a + bφ.
  im-raw : ∀ c a k l → c * (- ((+ 5) * l)) + ((+ 5) * k) * (a + (+ 5) * l) + ((+ 5) * k) * (- ((+ 5) * l))
                       ≡ (+ 5) * (k * a - c * l)
  im-raw = solve-∀

  im-conj : ∀ c e a b k l → e ≡ (+ 5) * k → b ≡ (+ 5) * l →
            c * (- b) + e * (a + b) + e * (- b) ≡ (+ 5) * (k * a - c * l)
  im-conj c e a b k l refl refl = im-raw c a k l

  im-ι : ∀ e f n → e * + 0 + f * n + f * + 0 ≡ f * n
  im-ι = solve-∀

  cop-raw : ∀ p v q a b → (p * v) * (+ 5) + (q * b) * a ≡ p * ((+ 5) * v) + q * (a * b)
  cop-raw = solve-∀

-- Fifth roots, with the unit and w = d⁵ already separated.
extract-aux : ∀ x d η → CPG.Unit η → x ≡ CPG.pow d 5 ⊗ η → UR.Div5 (proj₂ x) →
              CPZ.Coprime ((+ 5) * proj₂ x) (N x) → Σ G λ y → x ≡ CPG.pow y 5
extract-aux x d@(du , dv) η u xeq (k , xk) (p , q , e) = d ⊗ proj₁ rt , trans xeq (trans (cong (w ⊗_) rt′) (sym (CPG.pow-* d (proj₁ rt) 5)))
  where
  w : G
  w = CPG.pow d 5
  Nx : N x ≡ N w * N η
  Nx = trans (cong N xeq) (N-mul w η)
  -- 5 ∣ im w
  im-w : proj₂ w ≡ (+ 5) * (dv * Q du dv)
  im-w = trans (im-pow5 du dv) (ZP.*-assoc (+ 5) dv (Q du dv))
  -- 5 is coprime to N w
  c5 : (p * proj₂ x) * (+ 5) + (q * N η) * N w ≡ + 1
  c5 = trans (cop-raw p (proj₂ x) q (N w) (N η)) (trans (cong (λ z → p * ((+ 5) * proj₂ x) + q * z) (sym Nx)) e)
  E : x ⊗ conj w ≡ η ⊗ ι (N w)
  E = trans (cong (_⊗ conj w) xeq)
        (trans (solve 3 (λ w η c → (w :* η) :* c := η :* (w :* c)) refl w η (conj w)) (cong (η ⊗_) (conj-prod w)))
  fN : proj₂ η * N w ≡ (+ 5) * (k * proj₁ w - proj₁ x * (dv * Q du dv))
  fN = trans (sym (im-ι (proj₁ η) (proj₂ η) (N w))) (trans (sym (cong proj₂ E)) (im-conj (proj₁ x) (proj₂ x) (proj₁ w) (proj₂ w) k (dv * Q du dv) xk im-w))
  div5η : UR.Div5 (proj₂ η)
  div5η = _ , div5 (p * proj₂ x) (q * N η) (N w) (proj₂ η) _ c5 fN
  rt : Σ G λ r → η ≡ UR.pow5 r
  rt = UR.unit-root η (unit-norm η u) div5η
  rt′ : η ≡ CPG.pow (proj₁ rt) 5
  rt′ = trans (proj₂ rt) (pow-agree 5 (proj₁ rt))

-- Fifth root extraction (`extract` in GoldenFive.lean): N x = s⁵, 5 ∣ im x and
-- 5·im x coprime to N x give x = y⁵.
extract : ∀ x s → UR.Div5 (proj₂ x) → N x ≡ CPZ.pow s 5 → CPZ.Coprime ((+ 5) * proj₂ x) (N x) →
          Σ G λ y → x ≡ CPG.pow y 5
extract x s d5 Ns cop with CPG.coprime-power zero? cancelG golden-gcd x (conj x) (ι s) 4 (conjugates x cop)
                              (trans (conj-prod x) (trans (cong ι Ns) (ι-pow 5 s)))
... | d , η , u , xeq = extract-aux x d η u xeq d5 cop
