------------------------------------------------------------------------
-- Noninterference by unwinding
--
-- A deterministic system has states S, a step function and an
-- observation map obs : S → O (what an attacker sees: public outputs,
-- or a leakage trace such as memory addresses and branch outcomes).
-- A relation _~_ ("agree on public data") is an unwinding relation if
--
--   * it is preserved by steps:  s ~ t → step s ~ step t, and
--   * observations respect it:   s ~ t → obs s ≡ obs t.
--
-- Then runs from related states produce identical observation traces
-- (`unwinding`): secrets do not influence what is observed.  With obs
-- the leakage of each step this is the constant-time property.  Systems
-- with unwinding relations compose in parallel (`product`) and in
-- sequence (`sequence`).
--
-- References: J. A. Goguen and J. Meseguer, "Unwinding and inference
-- control", IEEE Symposium on Security and Privacy 1984,
-- doi:10.1109/SP.1984.10019 (unwinding theorem); G. Barthe, B. Grégoire
-- and V. Laporte, "Secure compilation of side-channel countermeasures:
-- the case of cryptographic constant-time", CSF 2018,
-- doi:10.1109/CSF.2018.00031 (constant time as noninterference of
-- leakage traces).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Semantics.Noninterference where

open import Level using (Level; _⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Relation.Binary.Core using (Rel)

record System {s o} (S : Set s) (O : Set o) : Set (s ⊔ o) where
  field
    step : S → S
    obs  : S → O

  trace : ∀ n → S → Vec O n
  trace zero    x = []
  trace (suc n) x = obs x ∷ trace n (step x)

record Unwinding {s o r} {S : Set s} {O : Set o} (M : System S O) (_~_ : Rel S r)
       : Set (s ⊔ o ⊔ r) where
  open System M
  field
    step-~ : ∀ {x y} → x ~ y → step x ~ step y
    obs-~  : ∀ {x y} → x ~ y → obs x ≡ obs y

  unwinding : ∀ n {x y} → x ~ y → trace n x ≡ trace n y
  unwinding zero    _   = refl
  unwinding (suc n) x~y = cong₂ _∷_ (obs-~ x~y) (unwinding n (step-~ x~y))

-- Parallel composition: run two systems side by side.
product : ∀ {s₁ s₂ o₁ o₂} {S₁ : Set s₁} {S₂ : Set s₂} {O₁ : Set o₁} {O₂ : Set o₂} →
          System S₁ O₁ → System S₂ O₂ → System (S₁ × S₂) (O₁ × O₂)
product M N = record
  { step = λ (x , y) → System.step M x , System.step N y
  ; obs  = λ (x , y) → System.obs M x , System.obs N y }

product-unwinding : ∀ {s₁ s₂ o₁ o₂ r₁ r₂} {S₁ : Set s₁} {S₂ : Set s₂}
  {O₁ : Set o₁} {O₂ : Set o₂} {M : System S₁ O₁} {N : System S₂ O₂}
  {_~₁_ : Rel S₁ r₁} {_~₂_ : Rel S₂ r₂} →
  Unwinding M _~₁_ → Unwinding N _~₂_ →
  Unwinding (product M N) (λ (x , y) (x′ , y′) → x ~₁ x′ × y ~₂ y′)
product-unwinding U V = record
  { step-~ = λ (p , q) → Unwinding.step-~ U p , Unwinding.step-~ V q
  ; obs-~  = λ (p , q) → cong₂ _,_ (Unwinding.obs-~ U p) (Unwinding.obs-~ V q) }

-- Sequential composition: a step of M followed by a step of N on the
-- same state, observing both.
sequence : ∀ {s o₁ o₂} {S : Set s} {O₁ : Set o₁} {O₂ : Set o₂} →
           System S O₁ → System S O₂ → System S (O₁ × O₂)
sequence M N = record
  { step = λ x → System.step N (System.step M x)
  ; obs  = λ x → System.obs M x , System.obs N (System.step M x) }

sequence-unwinding : ∀ {s o₁ o₂ r} {S : Set s} {O₁ : Set o₁} {O₂ : Set o₂}
  {M : System S O₁} {N : System S O₂} {_~_ : Rel S r} →
  Unwinding M _~_ → Unwinding N _~_ → Unwinding (sequence M N) _~_
sequence-unwinding U V = record
  { step-~ = λ p → Unwinding.step-~ V (Unwinding.step-~ U p)
  ; obs-~  = λ p → cong₂ _,_ (Unwinding.obs-~ U p) (Unwinding.obs-~ V (Unwinding.step-~ U p)) }
