{-# OPTIONS --safe --without-K #-}
-- Toy KEMs over Bool that exercise the interface. They have no security:
-- the "public key" is the secret key.
module KEM.Examples where

open import Data.Bool.Base using (Bool; true; false; _xor_; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import KEM.Base using (KEM)
import KEM.Hybrid as Hybrid
import KEM.Failure
import Data.Nat.Properties as NP
import Probability.Counting as Count
open KEM.Failure NP.+-*-commutativeSemiring using (fails)

-- Key c, ciphertext c ⊕ s: always correct.
pad : KEM
pad = record { Seed = Bool ; PublicKey = Bool ; SecretKey = Bool ; Coins = Bool ; Key = Bool ; Ciphertext = Bool
             ; keygen = λ s → s , s ; encaps = λ p c → c , (c xor p) ; decaps = λ s ct → ct xor s }

-- Decapsulation ignores the ciphertext: correct exactly when the key is false.
lossy : KEM
lossy = record pad′ { decaps = λ _ _ → false }
  where pad′ = pad

pad-correct : ∀ s c → KEM.Correct pad s c
pad-correct true false = refl
pad-correct true true = refl
pad-correct false false = refl
pad-correct false true = refl

-- Combiner: XOR of the component keys (no binding of ciphertexts or keys).
xor-combiner : Hybrid.Combiner pad lossy Bool
xor-combiner ka kb _ _ _ _ = ka xor kb

trial : Fin 4 → Bool × Bool
trial zero = false , false
trial (suc zero) = false , true
trial (suc (suc zero)) = true , false
trial (suc (suc (suc zero))) = true , true

first second : Fin 4 → Bool
first i = let (a , _) = trial i in a
second i = let (_ , b) = trial i in b

-- Over the four uniform coin pairs with seeds (true, true): the lossy
-- component fails on 2, the pad on 0, and the hybrid on 2 ≤ 0 + 2.
lossy-failures : Count.Pr (λ _ → 1) (λ i → fails lossy BP._≟_ true (second i)) ≡ 2
lossy-failures = refl

hybrid-failures : Count.Pr (λ _ → 1) (λ i → fails (Hybrid.hybrid pad lossy xor-combiner) BP._≟_ (true , true) (first i , second i)) ≡ 2
hybrid-failures = refl
