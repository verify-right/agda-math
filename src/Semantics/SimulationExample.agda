{-# OPTIONS --safe --without-K #-}

-- A counter on ℕ is simulated by a two-state toggle via n ↦ n mod 2,
-- so every trace of the counter is a trace of the toggle.  The
-- simulated run is computed from the counter's run.
module Semantics.SimulationExample where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Semantics.Simulation

data Tick : Set where tick : Tick

parity : ℕ → Bool
parity zero = false
parity (suc n) = not (parity n)

Counter : LTS Tick _
Counter = record
  { State = ℕ ; Init = λ n → n ≡ 0 ; Step = λ n _ n′ → n′ ≡ suc n }

Toggle : LTS Tick _
Toggle = record
  { State = Bool ; Init = λ b → b ≡ false ; Step = λ b _ b′ → b′ ≡ not b }

abstraction : Simulation Counter Toggle _
abstraction = record
  { R = λ n b → b ≡ parity n
  ; init = λ { refl → false , refl , refl }
  ; step = λ { {x = n} refl refl → not (parity n) , refl , refl } }

three-ticks : Trace Counter (tick ∷ tick ∷ tick ∷ [])
three-ticks = 0 , 3 , refl , refl ∷ (refl ∷ (refl ∷ done))

-- The simulated trace ends in the toggle state `true` (= parity 3).
toggle-trace : proj₁ (Data.Product.Base.proj₂ (traces abstraction three-ticks)) ≡ true
toggle-trace = refl
