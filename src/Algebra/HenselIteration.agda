{-# OPTIONS --safe --without-K #-}
-- Iterated multivariate Hensel lifting with a fixed approximate inverse.
--
-- Let F = (F₁, …, F_m) be term lists in k variables (`Certificate.Macaulay`)
-- and J(a) = (∂ⱼFᵢ(a)) its Jacobian. The entries are values of the formal
-- partials (`HenselSystem.eval-partial`), so the first-order Taylor
-- identity applied to ∂ⱼFᵢ gives
--   J(a + q·h) = J(a) + q·Δ(a, h)                          (`jac-shift`).
-- Hence if J(a)·V = I + π·W and q = π·q′, then
--   J(a + q·h)·V = I + π·(W + q′·Δ·V)                      (`unit-shift`):
-- V stays an inverse of the Jacobian modulo π along the iteration.
-- An approximation at level e (`Approx e`) is a point a with
-- F(a) = π^(e+1)·t and J(a)·V = I + π·W. One `HenselSystem.lift` step with
-- q = π^(e+1) gives level e + 1 (`step`); the new point is congruent to
-- the old one modulo π^(e+1) (`step-congruent`); `iterate` repeats it.
-- Uniqueness within the residue class is `HenselSystem.System.unique`.
-- Precision grows linearly (one power of π per step) because V is fixed;
-- quadratic growth (Newton with updated inverse) is not treated here.
-- Constructive counterpart of the iterated lifting in OpenAI math
--   (pinned 2c4c41b), lean/OAI/NumberTheory/Transcendence/Deep/Et/Hensel.lean.
-- Reference: D. Eisenbud, Commutative Algebra with a View Toward Algebraic
--   Geometry, GTM 150, Springer, 1995, Chapter 7 (Hensel's lemma).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.HenselIteration {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Vec.Base using (Vec; lookup)
open import Data.Vec.Properties using (lookup-zipWith)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Relation.Binary.PropositionalEquality as P
open import Certificate.Macaulay isRing using (Ring; SPoly; evalS)
open import Algebra.HenselSystem isRing
open CommutativeRing Ring using (_+_; _*_; 0#; 1#)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (∑-distrib-+)
import Matrix.Base (CommutativeRing.semiring Ring) as MB
open MB using (Matrix; _·_; I; sum; sum-cong-≋; *-distribˡ-sum)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_)
open P.≡-Reasoning

-- πᵉ.
pow : A → ℕ → A
pow π zero = 1#
pow π (suc e) = π * pow π e

module Jacobian {m k} (F : Fin m → SPoly k) where

  Jat : Vec A k → Matrix m k
  Jat a i j = jac (F i) a j

  -- Δ(a, h): the first-order change of ∂ⱼFᵢ.
  drift : A → Vec A k → Vec A k → Matrix m k
  drift q a h i j = sum {k} (λ l → jac (partial j (F i)) a l * lookup h l) + q * Taylor.remainderS q (partial j (F i)) a h

  jac-shift : ∀ q a h i j → Jat (Taylor.shift q a h) i j ≡ Jat a i j + q * drift q a h i j
  jac-shift q a h i j = begin
    jac (F i) (shift a h) j                   ≡⟨ sym (eval-partial j (F i) (shift a h)) ⟩
    evalS P (shift a h)                       ≡⟨ eval-expand P a h ⟩
    evalS P a + q * L + q * q * R             ≡⟨ cong (λ z → z + q * L + q * q * R) (eval-partial j (F i) a) ⟩
    jac (F i) a j + q * L + q * q * R         ≡⟨ solve 4 (λ x q l r → x :+ q :* l :+ q :* q :* r := x :+ q :* (l :+ q :* r)) refl (jac (F i) a j) q L R ⟩
    jac (F i) a j + q * drift q a h i j       ∎
    where
    open Taylor q
    P = partial j (F i)
    L = sum {k} (λ l → jac P a l * lookup h l)
    R = remainderS P a h

  unit-shift : ∀ (V : Matrix k m) π′ q′ (W : Matrix m m) a h → (∀ i l → (Jat a · V) i l ≡ I i l + π′ * W i l) →
    let q = π′ * q′ in ∀ i l → (Jat (Taylor.shift q a h) · V) i l ≡ I i l + π′ * (W i l + q′ * (drift q a h · V) i l)
  unit-shift V π′ q′ W a h unit i l = begin
    sum {k} (λ j → Jat a′ i j * V j l)
      ≡⟨ sum-cong-≋ {k} (λ j → trans (cong (_* V j l) (jac-shift q a h i j))
           (solve 4 (λ x q d v → (x :+ q :* d) :* v := x :* v :+ q :* (d :* v)) refl (Jat a i j) q (D i j) (V j l))) ⟩
    sum {k} (λ j → Jat a i j * V j l + q * (D i j * V j l))
      ≡⟨ ∑-distrib-+ (λ j → Jat a i j * V j l) (λ j → q * (D i j * V j l)) ⟩
    (Jat a · V) i l + sum {k} (λ j → q * (D i j * V j l))
      ≡⟨ cong₂ _+_ (unit i l) (sym (*-distribˡ-sum q (λ j → D i j * V j l))) ⟩
    I i l + π′ * W i l + q * (D · V) i l
      ≡⟨ solve 5 (λ e p w q′ x → e :+ p :* w :+ p :* q′ :* x := e :+ p :* (w :+ q′ :* x)) refl (I i l) π′ (W i l) q′ ((D · V) i l) ⟩
    I i l + π′ * (W i l + q′ * (D · V) i l) ∎
    where
    q = π′ * q′
    a′ = Taylor.shift q a h
    D = drift q a h

module Lifting {m k} (F : Fin m → SPoly k) (π : A) (V : Matrix k m) where
  open Jacobian F public

  -- A zero modulo π^(e+1) with V inverting the Jacobian modulo π.
  record Approx (e : ℕ) : Set where
    field
      point : Vec A k
      residual : Matrix m 1
      error : Matrix m m
      root : ∀ i → evalS (F i) point ≡ pow π (suc e) * residual i F.zero
      unit : ∀ i l → (Jat point · V) i l ≡ I i l + π * error i l
  open Approx public

  step : ∀ {e} → Approx e → Approx (suc e)
  step {e} x = record
    { point = shift a h
    ; residual = λ i _ → witness t V W i
    ; error = λ i l → W i l + pow π e * (drift q a h · V) i l
    ; root = lift t V W (root x) (unit x)
    ; unit = unit-shift V π (pow π e) W a h (unit x)
    }
    where
    a = point x
    t = residual x
    W = error x
    open System F a π (pow π e)
    h = correction t V W

  -- The new point agrees with the old one modulo π^(e+1).
  step-congruent : ∀ {e} (x : Approx e) j → Σ A λ h → lookup (point (step x)) j ≡ lookup (point x) j + pow π (suc e) * h
  step-congruent {e} x j = _ , lookup-zipWith (λ u v → u + pow π (suc e) * v) j (point x) _

  iterate : ∀ n {e} → Approx e → Approx (n ℕ.+ e)
  iterate zero x = x
  iterate (suc n) x = step (iterate n x)
