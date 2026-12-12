{-# OPTIONS --safe --without-K #-}
-- Second and fourth moments of Rademacher sums.
--
-- For coefficients a₁, …, aₙ in a commutative ring, sum f(x + Σ εᵢaᵢ) over
-- all 2ⁿ sign vectors ε ∈ {±1}ⁿ (`signs`). With s₂ = Σ aᵢ² and s₄ = Σ aᵢ⁴,
--   Σ_ε (x + Σ εᵢaᵢ)² = 2ⁿ·(x² + s₂)                               (`second`),
--   Σ_ε (x + Σ εᵢaᵢ)⁴ = 2ⁿ·(x⁴ + 6x²s₂ + 3s₂² − 2s₄)               (`fourth`).
-- Proof: induction on n with x generalized; the two signs of a new
-- coefficient a cancel the odd powers of a. At x = 0 this is the exact
-- fourth moment E(Σ εᵢaᵢ)⁴ = 3s₂² − 2s₄ ≤ 3s₂², Khintchine's inequality
-- for the fourth moment with its sharp constant 3; over an ordered ring
-- Σ_ε (Σ εᵢaᵢ)⁴ ≤ 2ⁿ·3s₂² (`Khintchine.khintchine`).
-- Reference: A. Khintchine, "Über dyadische Brüche", Math. Z. 18 (1923),
-- 109–116; U. Haagerup, "The best constants in the Khintchine inequality",
-- Studia Math. 70 (1981), 231–283.
open import Algebra.Bundles using (CommutativeRing)
module Combinatorics.RademacherMoments {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base as ℕ using (ℕ)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; con)
open import Data.Integer.Base using (+_)
import Probability.Order

-- Σ_ε f(x + Σ εᵢaᵢ).
signs : List Carrier → Carrier → (Carrier → Carrier) → Carrier
signs [] x f = f x
signs (a ∷ as) x f = signs as (x + a) f + signs as (x - a) f

-- 2ⁿ as a ring element.
two^ : List Carrier → Carrier
two^ [] = 1#
two^ (a ∷ as) = (1# + 1#) * two^ as

s₂ s₄ : List Carrier → Carrier
s₂ [] = 0#
s₂ (a ∷ as) = a * a + s₂ as
s₄ [] = 0#
s₄ (a ∷ as) = a * a * (a * a) + s₄ as

sq : Carrier → Carrier
sq y = y * y

quad : Carrier → Carrier
quad y = y * y * (y * y)

private
  signs-cong : ∀ as x {f g : Carrier → Carrier} → (∀ y → f y ≈ g y) → signs as x f ≈ signs as x g
  signs-cong [] x e = e x
  signs-cong (a ∷ as) x e = +-cong (signs-cong as (x + a) e) (signs-cong as (x - a) e)

second : ∀ as x → signs as x sq ≈ two^ as * (x * x + s₂ as)
second [] x = solve 1 (λ x → x :* x := con (+ 1) :* (x :* x :+ con (+ 0))) refl x
second (a ∷ as) x = begin
  signs as (x + a) sq + signs as (x - a) sq
    ≈⟨ +-cong (second as (x + a)) (second as (x - a)) ⟩
  two^ as * ((x + a) * (x + a) + s₂ as) + two^ as * ((x - a) * (x - a) + s₂ as)
    ≈⟨ solve 4 (λ t x a s → t :* ((x :+ a) :* (x :+ a) :+ s) :+ t :* ((x :- a) :* (x :- a) :+ s)
                 := (con (+ 1) :+ con (+ 1)) :* t :* (x :* x :+ (a :* a :+ s))) refl (two^ as) x a (s₂ as) ⟩
  two^ (a ∷ as) * (x * x + s₂ (a ∷ as)) ∎

-- x⁴ + 6x²s₂ + 3s₂² − 2s₄.
fourth-value : List Carrier → Carrier → Carrier
fourth-value as x = x * x * (x * x) + (con6 * (x * x)) * s₂ as + con3 * (s₂ as * s₂ as) - (1# + 1#) * s₄ as
  where
  con3 con6 : Carrier
  con3 = 1# + 1# + 1#
  con6 = con3 + con3

fourth : ∀ as x → signs as x quad ≈ two^ as * fourth-value as x
fourth [] x = trans (solve 1 (λ x → x :* x :* (x :* x) := con (+ 1) :* (x :* x :* (x :* x) :+ (((con (+ 1) :+ con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1) :+ con (+ 1))) :* (x :* x)) :* con (+ 0) :+ (con (+ 1) :+ con (+ 1) :+ con (+ 1)) :* (con (+ 0) :* con (+ 0)) :- (con (+ 1) :+ con (+ 1)) :* con (+ 0))) refl x)
  (*-congʳ refl)
fourth (a ∷ as) x = begin
  signs as (x + a) quad + signs as (x - a) quad
    ≈⟨ +-cong (fourth as (x + a)) (fourth as (x - a)) ⟩
  two^ as * fourth-value as (x + a) + two^ as * fourth-value as (x - a)
    ≈⟨ solve 5 (λ t x a s u →
         let c3 = con (+ 1) :+ con (+ 1) :+ con (+ 1) ; c6 = c3 :+ c3 ; c2 = con (+ 1) :+ con (+ 1) in
         t :* ((x :+ a) :* (x :+ a) :* ((x :+ a) :* (x :+ a)) :+ (c6 :* ((x :+ a) :* (x :+ a))) :* s :+ c3 :* (s :* s) :- c2 :* u)
         :+ t :* ((x :- a) :* (x :- a) :* ((x :- a) :* (x :- a)) :+ (c6 :* ((x :- a) :* (x :- a))) :* s :+ c3 :* (s :* s) :- c2 :* u)
         := c2 :* t :* (x :* x :* (x :* x) :+ (c6 :* (x :* x)) :* (a :* a :+ s) :+ c3 :* ((a :* a :+ s) :* (a :* a :+ s)) :- c2 :* (a :* a :* (a :* a) :+ u)))
         refl (two^ as) x a (s₂ as) (s₄ as) ⟩
  two^ (a ∷ as) * fourth-value (a ∷ as) x ∎

------------------------------------------------------------------------
-- Khintchine's inequality for the fourth moment.

module Khintchine {ℓ′} (O : Probability.Order.Ordered commutativeSemiring ℓ′)
  (square-nonneg : ∀ x → Probability.Order.Ordered._≤_ O 0# (x * x)) where

  open Probability.Order.Ordered O
  open import Probability.Order commutativeSemiring using (module Properties)
  open Properties O using (≤-refl)

  private
    two^-nonneg : ∀ as → 0# ≤ two^ as
    two^-nonneg [] = ≤-trans (≤-reflexive refl) 0≤1
    two^-nonneg (a ∷ as) = ≤-trans (≤-reflexive (sym (zeroʳ (1# + 1#))))
      (*-mono-nonneg (≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono 0≤1 0≤1)) (two^-nonneg as))

    s₄-nonneg : ∀ as → 0# ≤ s₄ as
    s₄-nonneg [] = ≤-refl
    s₄-nonneg (a ∷ as) = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (square-nonneg (a * a)) (s₄-nonneg as))

    minus-le : ∀ x y → 0# ≤ y → x - y ≤ x
    minus-le x y hy = ≤-trans (≤-reflexive (sym (+-identityʳ (x - y))))
      (≤-trans (+-mono ≤-refl hy) (≤-reflexive (solve 2 (λ x y → x :- y :+ y := x) refl x y)))

  khintchine : ∀ as → signs as 0# quad ≤ two^ as * ((1# + 1# + 1#) * (s₂ as * s₂ as))
  khintchine as = ≤-trans (≤-reflexive (fourth as 0#))
    (*-mono-nonneg (two^-nonneg as) (≤-trans (≤-reflexive value) (minus-le _ _ (two-s₄ as))))
    where
    two-s₄ : ∀ as → 0# ≤ (1# + 1#) * s₄ as
    two-s₄ as = ≤-trans (≤-reflexive (sym (zeroʳ (1# + 1#))))
      (*-mono-nonneg (≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono 0≤1 0≤1)) (s₄-nonneg as))
    value : fourth-value as 0# ≈ (1# + 1# + 1#) * (s₂ as * s₂ as) - (1# + 1#) * s₄ as
    value = solve 2 (λ s u → con (+ 0) :* con (+ 0) :* (con (+ 0) :* con (+ 0))
                              :+ ((con (+ 1) :+ con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1) :+ con (+ 1))) :* (con (+ 0) :* con (+ 0)) :* s
                              :+ (con (+ 1) :+ con (+ 1) :+ con (+ 1)) :* (s :* s) :- (con (+ 1) :+ con (+ 1)) :* u
                            := (con (+ 1) :+ con (+ 1) :+ con (+ 1)) :* (s :* s) :- (con (+ 1) :+ con (+ 1)) :* u) refl (s₂ as) (s₄ as)
