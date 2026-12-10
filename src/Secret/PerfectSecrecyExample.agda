{-# OPTIONS --safe --without-K #-}
-- The additive one-time pad on ℤ: to encrypt 7 as 3 the key must be -4.
-- Shift encryption on Fin 3 (enc k m = m + k mod 3) is indistinguishable,
-- so `key-bound` gives 3 ≤ 3.
module Secret.PerfectSecrecyExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-0-abelianGroup)
open import Data.Nat.Base using (_≤_)
open import Algebra.Bundles using (AbelianGroup)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Secret.PerfectSecrecy

open OneTimePad (AbelianGroup.group +-0-abelianGroup) using (otp-key)

key : otp-key (+ 7) (+ 3) ≡ -[1+ 3 ]
key = refl

-- Addition and subtraction modulo 3, by table.
shift : Fin 3 → Fin 3 → Fin 3
shift zero m = m
shift (suc zero) zero = suc zero
shift (suc zero) (suc zero) = suc (suc zero)
shift (suc zero) (suc (suc zero)) = zero
shift (suc (suc zero)) zero = suc (suc zero)
shift (suc (suc zero)) (suc zero) = zero
shift (suc (suc zero)) (suc (suc zero)) = suc zero

unshift : Fin 3 → Fin 3 → Fin 3
unshift zero c = c
unshift (suc zero) = shift (suc (suc zero))
unshift (suc (suc zero)) = shift (suc zero)

correct : ∀ k m → unshift k (shift k m) ≡ m
correct zero m = refl
correct (suc zero) zero = refl
correct (suc zero) (suc zero) = refl
correct (suc zero) (suc (suc zero)) = refl
correct (suc (suc zero)) zero = refl
correct (suc (suc zero)) (suc zero) = refl
correct (suc (suc zero)) (suc (suc zero)) = refl

open Scheme (λ k m → shift k m) unshift correct

-- The key shift k′ = c - m′ sends m′ to c = shift k m.
secret : Indistinguishable
secret k m m′ = unshift m′ (shift k m) , lemma m′ (shift k m)
  where
  lemma : ∀ m′ c → shift (unshift m′ c) m′ ≡ c
  lemma zero zero = refl
  lemma zero (suc zero) = refl
  lemma zero (suc (suc zero)) = refl
  lemma (suc zero) zero = refl
  lemma (suc zero) (suc zero) = refl
  lemma (suc zero) (suc (suc zero)) = refl
  lemma (suc (suc zero)) zero = refl
  lemma (suc (suc zero)) (suc zero) = refl
  lemma (suc (suc zero)) (suc (suc zero)) = refl

bound : 3 ≤ 3
bound = key-bound secret zero zero
