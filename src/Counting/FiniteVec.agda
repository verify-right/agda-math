{-# OPTIONS --safe --without-K #-}
-- Vectors over any finite type are finite.
--
-- Given an enumeration Fin M ↔ X (`Counting.Finite.Finite`), Vec X n is
-- enumerated by Fin (Mⁿ) (`vecs`), splitting off the head as in
-- `Counting.Finite.vectors` (which is the case X = Fin N). A count over
-- vectors of length n + 1 is a sum over the head of counts over the tail
-- (`count-cons`), and |Vec X n| = Mⁿ (`vecs-size`). Used to count tuples of
-- vectors, e.g. independent families over a finite field.
module Counting.FiniteVec where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
open import Data.Fin.Base as F using (Fin; combine)
open import Data.Fin.Properties using (*↔×; remQuot-combine)
open import Data.Product.Base using (_,_; _×_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Function.Bundles using (mk↔ₛ′)
open import Function.Properties.Inverse using (↔-trans)
open import Relation.Nullary using (does)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-cong-≋)
open import Counting.Finite using (Finite; size; to; from; strictlyInverseˡ; strictlyInverseʳ; count; indicator; sum-combine)

vecs : ∀ {X} → Finite X → ∀ n → Finite (Vec X n)
vecs E zero = record { size = 1 ; enumerate = mk↔ₛ′ (λ _ → []) (λ _ → F.zero) (λ { [] → refl }) (λ { F.zero → refl ; (F.suc ()) }) }
vecs {X} E (suc n) = record { size = size E * size V ; enumerate = ↔-trans *↔× (mk↔ₛ′ cons uncons cons-uncons uncons-cons) }
  where
  V = vecs E n
  cons : Fin (size E) × Fin (size V) → Vec X (suc n)
  cons (a , i) = to E a ∷ to V i
  uncons : Vec X (suc n) → Fin (size E) × Fin (size V)
  uncons (x ∷ w) = from E x , from V w
  cons-uncons : ∀ v → cons (uncons v) ≡ v
  cons-uncons (x ∷ w) = cong₂ _∷_ (strictlyInverseˡ E x) (strictlyInverseˡ V w)
  uncons-cons : ∀ p → uncons (cons p) ≡ p
  uncons-cons (a , i) = cong₂ _,_ (strictlyInverseʳ E a) (strictlyInverseʳ V i)

vecs-size : ∀ {X} (E : Finite X) n → size (vecs E n) ≡ size E ^ n
vecs-size E zero = refl
vecs-size E (suc n) = cong (size E *_) (vecs-size E n)

count-cons : ∀ {X} (E : Finite X) n {p} {P : Pred (Vec X (suc n)) p} (P? : Decidable P) →
  count (vecs E (suc n)) P? ≡ sum {size E} (λ a → count (vecs E n) (λ w → P? (to E a ∷ w)))
count-cons E n P? = trans step (ext {size E} (λ a → ext {size V} (λ i → cong g (remQuot-combine a i))))
  where
  ext : ∀ {m} {f h : Fin m → ℕ} → (∀ i → f i ≡ h i) → sum f ≡ sum h
  ext {f = f} {h} e = sum-cong-≋ {x = f} {y = h} e
  V = vecs E n
  g : Fin (size E) × Fin (size V) → ℕ
  g (b , k) = indicator (does (P? (to E b ∷ to V k)))
  step : count (vecs E (suc n)) P? ≡ sum {size E} (λ a → sum {size V} (λ i → g (F.remQuot (size V) (combine a i))))
  step = sum-combine (size E) (size V) (λ k → g (F.remQuot (size V) k))
