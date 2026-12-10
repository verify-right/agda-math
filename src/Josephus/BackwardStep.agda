{-# OPTIONS --safe --without-K #-}
-- The backward step map of the Josephus problem with every k-th person
-- eliminated, k ≥ 2:   step x = x + ⌊x / (k − 1)⌋ + 1.
--
-- Writing x = q(k − 1) + r with r < k − 1 gives step x = qk + (r + 1),
-- so step is a bijection from ℕ onto the numbers not divisible by k:
--   * step x mod k = (x mod (k − 1)) + 1 ≠ 0       (`step-mod`, `step-nonmultiple`);
--   * ⌊step x / k⌋ = ⌊x / (k − 1)⌋                  (`step-div`);
--   * step is injective                             (`step-injective`);
--   * every y with k ∤ y has a preimage             (`unstep`, `step-unstep`).
-- In the queue model, a non-eliminating tick at time t sends the person
-- at position x to time step x, which yields the backward-orbit formula
-- for the survivor; that part is not ported here.
-- Here k = suc m with m = suc m′ ≥ 1, so k ≥ 2 holds by construction.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Combinatorics/Enumerative/Josephus/StepFormula.lean,
--   `PaperLib.Nat.josephusStep`, `josephusStep_mod`, `josephusStep_div`,
--   `josephusStep_mod_ne_zero`, `josephusStepEquivNonMultiple`
--   (direct port; the equivalence is given as injectivity plus an
--   explicit section on non-multiples).
-- Reference: R. L. Graham, D. E. Knuth, O. Patashnik, Concrete
-- Mathematics, 2nd ed., §3.3 (the Josephus recurrence for general q).
module Josephus.BackwardStep (m′ : _) where

open import Data.Empty using (⊥-elim)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod
open import Data.Nat.Divisibility using (divides-refl)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)

m : ℕ
m = suc m′

k : ℕ
k = suc m

step : ℕ → ℕ
step x = x + x / m + 1

-- (r + q·n) / n = q for r < n.
div-unique : ∀ {n} .{{_ : NonZero n}} r q → r < n → (r + q * n) / n ≡ q
div-unique {n} r q r<n = begin
  (r + q * n) / n    ≡⟨ +-distrib-/-∣ʳ r (divides-refl q) ⟩
  r / n + q * n / n  ≡⟨ cong₂ _+_ (m<n⇒m/n≡0 r<n) (m*n/n≡m q n) ⟩
  q                  ∎
  where open ≡-Reasoning

mod-unique : ∀ {n} .{{_ : NonZero n}} r q → r < n → (r + q * n) % n ≡ r
mod-unique {n} r q r<n = trans ([m+kn]%n≡m%n r q n) (m<n⇒m%n≡m r<n)

-- step x = (x mod m + 1) + ⌊x / m⌋ · k.
step-split : ∀ x → step x ≡ suc (x % m) + (x / m) * k
step-split x = begin
  x + x / m + 1                          ≡⟨ cong (λ t → t + x / m + 1) (m≡m%n+[m/n]*n x m) ⟩
  x % m + (x / m) * m + x / m + 1        ≡⟨ arith (x % m) (x / m) m ⟩
  suc (x % m) + (x / m) * k              ∎
  where
  open ≡-Reasoning
  arith : ∀ r q n → r + q * n + q + 1 ≡ suc r + q * suc n
  arith = solve-∀

step-mod : ∀ x → step x % k ≡ suc (x % m)
step-mod x = trans (cong (_% k) (step-split x)) (mod-unique (suc (x % m)) (x / m) (s≤s (m%n<n x m)))

step-div : ∀ x → step x / k ≡ x / m
step-div x = trans (cong (_/ k) (step-split x)) (div-unique (suc (x % m)) (x / m) (s≤s (m%n<n x m)))

step-nonmultiple : ∀ x → ¬ step x % k ≡ 0
step-nonmultiple x e with () ← trans (sym (step-mod x)) e

step-injective : ∀ {x y} → step x ≡ step y → x ≡ y
step-injective {x} {y} e = begin
  x                        ≡⟨ m≡m%n+[m/n]*n x m ⟩
  x % m + (x / m) * m      ≡⟨ cong₂ (λ r q → r + q * m) mods divs ⟩
  y % m + (y / m) * m      ≡⟨ sym (m≡m%n+[m/n]*n y m) ⟩
  y                        ∎
  where
  open ≡-Reasoning
  mods : x % m ≡ y % m
  mods = suc-injective (trans (sym (step-mod x)) (trans (cong (_% k) e) (step-mod y)))
  divs : x / m ≡ y / m
  divs = trans (sym (step-div x)) (trans (cong (_/ k) e) (step-div y))

-- The preimage of y with y mod k = r + 1.
unstep : ℕ → ℕ
unstep y = pred (y % k) + (y / k) * m

step-unstep : ∀ y → ¬ y % k ≡ 0 → step (unstep y) ≡ y
step-unstep y ne with y % k in eq | m%n<n y k
... | zero | _ = ⊥-elim (ne refl)
... | suc r | s≤s r<m = begin
  step (r + q * m)                                     ≡⟨ step-split (r + q * m) ⟩
  suc ((r + q * m) % m) + ((r + q * m) / m) * k         ≡⟨ cong₂ (λ a b → suc a + b * k) (mod-unique r q r<m) (div-unique r q r<m) ⟩
  suc r + q * k                                        ≡⟨ cong (_+ q * k) (sym eq) ⟩
  y % k + (y / k) * k                                  ≡⟨ sym (m≡m%n+[m/n]*n y k) ⟩
  y                                                    ∎
  where
  open ≡-Reasoning
  q = y / k
