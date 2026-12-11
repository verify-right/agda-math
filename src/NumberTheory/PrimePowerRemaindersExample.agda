{-# OPTIONS --safe --without-K #-}
-- Prime-power CRT remainders over ℤ, computed by monic division and
-- predicted by the block theorems.
--
-- p = 2, e = 2 (n = 4, h = 2): w = 3 + X + 4X² + X³ = [3,1] + X²[4,1].
--   w mod Φ₄ = 1 + X²: [3−4, 1−1] = [−1, 0];   w mod X² − 1: [7, 2].
--   Next level (h = 1): [7,2] mod Φ₂ = X + 1: [5];  mod X − 1: [9].
-- p = 3, e = 2 (n = 9, h = 3): w = 1 + 2X + ⋯ + 9X⁸, blocks [1,2,3],[4,5,6],[7,8,9].
--   w mod Φ₉ = 1 + X³ + X⁶: [−6,−6,−6,−3,−3,−3];  w mod X³ − 1: [12,15,18].
--   Next level (h = 1): [12,15,18] mod Φ₃: [−6,−3];  mod X − 1: [45].
module NumberTheory.PrimePowerRemaindersExample where

open import Data.Nat.Base as ℕ using (ℕ; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing; _≟_; i*j≡0⇒i≡0∨j≡0; +-injective)
open import Data.List.Base as List using (upTo)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺; upTo⁺)
open import Data.Product.Base using (_,_)
import Data.Vec.Base
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)
open import NumberTheory.PrimePowerRemainders +-*-commutativeRing
import Polynomial.Monic +-*-commutativeRing as M

-- ℤ is a domain with decidable equality and points 0, 1, …, n.
open Domain _≟_ (λ a b → i*j≡0⇒i≡0∨j≡0 a) (λ n →
  List.map +_ (upTo (suc n)) , map⁺ +-injective (upTo⁺ (suc n)) ,
  subst (n ℕ.<_) (sym (trans (LP.length-map +_ (upTo (suc n))) (LP.length-upTo (suc n)))) (ℕP.n<1+n n))

-- p = 2, e = 2.
four-phi : M.remainder (phi-lower 1 2) (+ 3 ∷ + 1 ∷ + 4 ∷ + 1 ∷ []) ≡ -[1+ 0 ] ∷ + 0 ∷ []
four-phi = refl

four-cycle : M.remainder (cycle-lower 2) (+ 3 ∷ + 1 ∷ + 4 ∷ + 1 ∷ []) ≡ + 7 ∷ + 2 ∷ []
four-cycle = refl

two-phi : M.remainder (phi-lower 1 1) (+ 7 ∷ + 2 ∷ []) ≡ + 5 ∷ []
two-phi = refl

two-cycle : M.remainder (cycle-lower 1) (+ 7 ∷ + 2 ∷ []) ≡ + 9 ∷ []
two-cycle = refl

-- The theorems give the same remainders for every w; here for w above.
four-phi-theorem = phi-remainder ((+ 3 ∷ + 1 ∷ []) ∷ []) (+ 4 ∷ + 1 ∷ [])
four-cycle-theorem = cycle-remainder ((+ 3 ∷ + 1 ∷ []) ∷ []) (+ 4 ∷ + 1 ∷ [])

-- p = 3, e = 2.
nine : Data.Vec.Base.Vec ℤ 9
nine = + 1 ∷ + 2 ∷ + 3 ∷ + 4 ∷ + 5 ∷ + 6 ∷ + 7 ∷ + 8 ∷ + 9 ∷ []

nine-phi : M.remainder (phi-lower 2 3) nine ≡ -[1+ 5 ] ∷ -[1+ 5 ] ∷ -[1+ 5 ] ∷ -[1+ 2 ] ∷ -[1+ 2 ] ∷ -[1+ 2 ] ∷ []
nine-phi = refl

nine-cycle : M.remainder (cycle-lower 3) nine ≡ + 12 ∷ + 15 ∷ + 18 ∷ []
nine-cycle = refl

three-phi : M.remainder (phi-lower 2 1) (+ 12 ∷ + 15 ∷ + 18 ∷ []) ≡ -[1+ 5 ] ∷ -[1+ 2 ] ∷ []
three-phi = refl

three-cycle : M.remainder (cycle-lower 1) (+ 12 ∷ + 15 ∷ + 18 ∷ []) ≡ + 45 ∷ []
three-cycle = refl

nine-phi-theorem = phi-remainder ((+ 1 ∷ + 2 ∷ + 3 ∷ []) ∷ (+ 4 ∷ + 5 ∷ + 6 ∷ []) ∷ []) (+ 7 ∷ + 8 ∷ + 9 ∷ [])
