{-# OPTIONS --safe --without-K #-}
-- Newton–Hensel lifting with quadratic precision growth.
--
-- Refinement of an approximate inverse (`refine`): if J·V = I + π·W, then
-- V′ = V − π·V·W satisfies
--   J·V′ = I + π·W − π·(I + π·W)·W = I − π²·W²,
-- so V′ inverts J modulo π². A Newton approximation (`Approx`) is a point a,
-- a modulus q, a residual t with F(a) = q·t, and V, W with
-- J(a)·V = I + q·W. One step (`step`) applies `HenselSystem.lift` with
-- π = q, q′ = 1, giving F(a′) = q²·w at a′ = a − q·V·t; then
-- `Jacobian.unit-shift` gives J(a′)·V = I + q·W₁, and `refine` gives
-- J(a′)·V′ = I + q²·(−W₁²). The modulus squares at every step, so after n
-- steps from q it is q^(2ⁿ) (`iterate`), and each new point agrees with the
-- previous one modulo the previous modulus (`step-congruent`).
-- Compare `Algebra.HenselIteration` (fixed V, one factor π per step).
-- Reference: D. Eisenbud, Commutative Algebra with a View Toward Algebraic
--   Geometry, GTM 150, Springer, 1995, Chapter 7 (Hensel's lemma and
--   Newton's method).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.HenselNewton {A : Set}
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
open import Algebra.HenselIteration isRing using (module Jacobian)
open CommutativeRing Ring using (_+_; _*_; -_; _-_; 0#; 1#; *-identityʳ)
import Matrix.Base (CommutativeRing.semiring Ring) as MB
open MB using (Matrix; _·_; I; sum)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
open import Data.Integer.Base using (+_)
open P.≡-Reasoning

private
  -- Σⱼ xⱼ·(yⱼ − c·zⱼ) = Σ xy − c·Σ xz.
  dot-sub : ∀ {n} (x y z : Fin n → A) c → sum (λ j → x j * (y j - c * z j)) ≡ sum (λ j → x j * y j) - c * sum (λ j → x j * z j)
  dot-sub {zero} x y z c = solve 1 (λ c → con (+ 0) := con (+ 0) :- c :* con (+ 0)) refl c
  dot-sub {suc n} x y z c = trans (cong (_+_ (x F.zero * (y F.zero - c * z F.zero))) (dot-sub (λ j → x (F.suc j)) (λ j → y (F.suc j)) (λ j → z (F.suc j)) c))
    (solve 6 (λ a b d c s t → a :* (b :- c :* d) :+ (s :- c :* t) := (a :* b :+ s) :- c :* (a :* d :+ t)) refl
      (x F.zero) (y F.zero) (z F.zero) c (sum (λ j → x (F.suc j) * y (F.suc j))) (sum (λ j → x (F.suc j) * z (F.suc j))))

-- J·V = I + π·W  ⇒  J·(V − π·V·W) = I + π²·(−W²).
refine : ∀ {m k} (J : Matrix m k) (V : Matrix k m) (W : Matrix m m) π →
  (∀ i l → (J · V) i l ≡ I i l + π * W i l) →
  ∀ i l → (J · (λ j l′ → V j l′ - π * (V · W) j l′)) i l ≡ I i l + (π * π) * - (W · W) i l
refine {m} {k} J V W π unit i l = begin
  sum (λ j → J i j * (V j l - π * (V · W) j l))
    ≡⟨ dot-sub (J i) (λ j → V j l) (λ j → (V · W) j l) π ⟩
  (J · V) i l - π * (J · (V · W)) i l
    ≡⟨ cong₂ (λ u v → u - π * v) (unit i l) (sym (MB.·-assoc J V W i l)) ⟩
  I i l + π * W i l - π * ((J · V) · W) i l
    ≡⟨ cong (λ v → I i l + π * W i l - π * v) (trans (MB.sum-cong-≋ {m} (λ j → cong (_* W j l) (unit i j))) (near-identity π W (λ j → W j l) i)) ⟩
  I i l + π * W i l - π * (W i l + π * (W · W) i l)
    ≡⟨ solve 4 (λ e p w v → e :+ p :* w :- p :* (w :+ p :* v) := e :+ (p :* p) :* (:- v)) refl (I i l) π (W i l) ((W · W) i l) ⟩
  I i l + (π * π) * - (W · W) i l ∎

module Newton {m k} (F : Fin m → SPoly k) where
  open Jacobian F

  record Approx : Set where
    field
      point : Vec A k
      modulus : A
      residual : Matrix m 1
      inv : Matrix k m
      error : Matrix m m
      root : ∀ i → evalS (F i) point ≡ modulus * residual i F.zero
      unit : ∀ i l → (Jat point · inv) i l ≡ I i l + modulus * error i l
  open Approx public

  step : Approx → Approx
  step x = record
    { point = a′
    ; modulus = q * q
    ; residual = λ i _ → witness t V W i
    ; inv = λ j l → V j l - q * (V · W₁) j l
    ; error = λ i l → - (W₁ · W₁) i l
    ; root = λ i → trans (lift t V W root₁ (unit x) i) (cong (λ z → (q * z) * witness t V W i) (*-identityʳ q))
    ; unit = refine (Jat a′) V W₁ q (unit-shift V q 1# W a h (unit x))
    }
    where
    a = point x
    q = modulus x
    t = residual x
    V = inv x
    W = error x
    open System F a q 1# using (lift; witness; correction)
    h = correction t V W
    a′ = Taylor.shift (q * 1#) a h
    W₁ : Matrix m m
    W₁ i l = W i l + 1# * (drift (q * 1#) a h · V) i l
    root₁ : ∀ i → evalS (F i) a ≡ (q * 1#) * t i F.zero
    root₁ i = trans (root x i) (cong (_* t i F.zero) (sym (*-identityʳ q)))

  -- The new point agrees with the old one modulo the old modulus.
  step-congruent : ∀ (x : Approx) j → Σ A λ h → lookup (point (step x)) j ≡ lookup (point x) j + (modulus x * 1#) * h
  step-congruent x j = _ , lookup-zipWith (λ u v → u + (modulus x * 1#) * v) j (point x) _

  iterate : ℕ → Approx → Approx
  iterate zero x = x
  iterate (suc n) x = step (iterate n x)

  -- The modulus after n steps is q^(2ⁿ).
  square-pow : A → ℕ → A
  square-pow q zero = q
  square-pow q (suc n) = square-pow q n * square-pow q n

  modulus-iterate : ∀ n x → modulus (iterate n x) ≡ square-pow (modulus x) n
  modulus-iterate zero x = refl
  modulus-iterate (suc n) x = cong (λ z → z * z) (modulus-iterate n x)
