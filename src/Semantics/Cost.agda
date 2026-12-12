------------------------------------------------------------------------
-- A compositional cost model: the writer monad over (ℕ, +, 0)
--
-- A computation with cost returns a value together with the number of
-- primitive steps it spent.  Sequencing adds costs:
--
--   cost (m >>= f) = cost m + cost (f (value m))          (`cost->>=`),
--
-- and the monad laws hold (`left-identity`, `right-identity`, `assoc`),
-- so cost bounds compose along programs.  `mapM-cost` gives the cost of
-- mapping a computation over a list: if each call costs at most c, the
-- whole map costs at most c · length.  Costs are part of the
-- computation, so a bound is checked by the type checker or by running
-- the program; nothing is assumed about an external machine model.
--
-- Reference: N. A. Danielsson, "Lightweight semiformal time
-- complexity analysis for purely functional data structures", POPL 2008,
-- doi:10.1145/1328438.1328457 (a ticking monad for cost analysis).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Semantics.Cost where

open import Level using (Level)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

private variable
  a b c : Level
  A : Set a
  B : Set b
  C : Set c

Cost : Set a → Set a
Cost A = ℕ × A

cost : Cost A → ℕ
cost = proj₁

value : Cost A → A
value = proj₂

return : A → Cost A
return x = 0 , x

tick : Cost A → Cost A
tick (k , x) = 1 + k , x

infixl 1 _>>=_
_>>=_ : Cost A → (A → Cost B) → Cost B
(k , x) >>= f = k + cost (f x) , value (f x)

cost->>= : ∀ (m : Cost A) (f : A → Cost B) → cost (m >>= f) ≡ cost m + cost (f (value m))
cost->>= m f = refl

left-identity : ∀ (x : A) (f : A → Cost B) → (return x >>= f) ≡ f x
left-identity x f = refl

right-identity : ∀ (m : Cost A) → (m >>= return) ≡ m
right-identity (k , x) = cong (_, x) (ℕP.+-identityʳ k)

assoc : ∀ (m : Cost A) (f : A → Cost B) (g : B → Cost C) →
        ((m >>= f) >>= g) ≡ (m >>= λ x → f x >>= g)
assoc (k , x) f g = cong (_, value (g (value (f x))))
  (ℕP.+-assoc k (cost (f x)) (cost (g (value (f x)))))

mapM : (A → Cost B) → List A → Cost (List B)
mapM f []       = return []
mapM f (x ∷ xs) = f x >>= λ y → mapM f xs >>= λ ys → return (y ∷ ys)

mapM-cost : ∀ (f : A → Cost B) c → (∀ x → cost (f x) ≤ c) →
            ∀ xs → cost (mapM f xs) ≤ c * length xs
mapM-cost f c bound []       = z≤n
mapM-cost f c bound (x ∷ xs) =
  ℕP.≤-trans (ℕP.+-mono-≤ (bound x) (ℕP.≤-reflexive (ℕP.+-identityʳ _)))
    (ℕP.≤-trans (ℕP.+-monoʳ-≤ c (mapM-cost f c bound xs))
      (ℕP.≤-reflexive (sym (ℕP.*-suc c (length xs)))))
