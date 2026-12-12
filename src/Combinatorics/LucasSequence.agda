------------------------------------------------------------------------
-- Lucas sequences: addition formula and fast doubling
--
-- In a commutative ring, U₀ = 0, U₁ = 1, U_{k+2} = a U_{k+1} + b U_k
-- (Fibonacci numbers for a = b = 1).  Then
--
--   U_{m+n+1} = U_{m+1} U_{n+1} + b U_m U_n                (`addition`),
--
-- by induction on m.  With m = n this gives the doubling formulas
--   U_{2n+1} = U_{n+1}² + b U_n²,
--   U_{2n+2} = U_{n+1} (U_{n+2} + b U_n)        (`doubling-odd`, `doubling-even`),
-- the basis of O(log n) evaluation by binary digits of n (not yet
-- implemented here).
--
-- Reference: É. Lucas, "Théorie des fonctions numériques simplement
-- périodiques", American Journal of Mathematics 1, 1878; D. E. Knuth,
-- "The Art of Computer Programming", Vol. 1, §1.2.8, Eq. (6)
-- (F_{n+m} = F_m F_{n+1} + F_{m−1} F_n).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Combinatorics.LucasSequence {c ℓ} (R : CommutativeRing c ℓ)
  (a b : CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; con)

U : ℕ → Carrier
U zero          = 0#
U (suc zero)    = 1#
U (suc (suc k)) = a * U (suc k) + b * U k

addition : ∀ m n → U (m ℕ.+ n ℕ.+ 1) ≈ U (suc m) * U (suc n) + b * U m * U n
addition zero n = begin
  U (n ℕ.+ 1)            ≡⟨ P.cong U (ℕP.+-comm n 1) ⟩
  U (suc n)              ≈⟨ solve 3 (λ B u v → v := con (+ 1) :* v :+ B :* con (+ 0) :* u) refl b (U n) (U (suc n)) ⟩
  1# * U (suc n) + b * 0# * U n ∎
addition (suc m) n = begin
  U (suc m ℕ.+ n ℕ.+ 1)
    ≡⟨ P.cong U (shift m n) ⟩
  U (m ℕ.+ suc n ℕ.+ 1)
    ≈⟨ addition m (suc n) ⟩
  U (suc m) * U (suc (suc n)) + b * U m * U (suc n)
    ≈⟨ solve 7 (λ A B um um1 un un1 _ →
         um1 :* (A :* un1 :+ B :* un) :+ B :* um :* un1
         := (A :* um1 :+ B :* um) :* un1 :+ B :* um1 :* un)
         refl a b (U m) (U (suc m)) (U n) (U (suc n)) 0# ⟩
  U (suc (suc m)) * U (suc n) + b * U (suc m) * U n ∎
  where
  shift : ∀ m n → suc m ℕ.+ n ℕ.+ 1 ≡ m ℕ.+ suc n ℕ.+ 1
  shift m n = P.cong (ℕ._+ 1)
                (P.sym (ℕP.+-suc m n))

doubling-odd : ∀ n → U (n ℕ.+ n ℕ.+ 1) ≈ U (suc n) * U (suc n) + b * (U n * U n)
doubling-odd n = trans (addition n n)
  (+-cong refl (*-assoc b (U n) (U n)))

doubling-even : ∀ n → U (suc n ℕ.+ n ℕ.+ 1) ≈ U (suc n) * (U (suc (suc n)) + b * U n)
doubling-even n = trans (addition (suc n) n)
  (solve 4 (λ B un un1 un2 → un2 :* un1 :+ B :* un1 :* un := un1 :* (un2 :+ B :* un))
     refl b (U n) (U (suc n)) (U (suc (suc n))))
