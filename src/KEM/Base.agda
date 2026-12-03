{-# OPTIONS --safe --without-K #-}
-- Key-encapsulation mechanisms with explicit randomness, as in the
-- KeyGen/Encaps/Decaps syntax of FIPS 203 §6 and RFC 9958 §9. A KEM is
-- *correct at* (seed, coins) when decapsulation recovers the encapsulated
-- key. Every statement here is about correctness; none is about security.
module KEM.Base where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

record KEM : Set₁ where
  field
    Seed PublicKey SecretKey Coins Key Ciphertext : Set
    keygen : Seed → PublicKey × SecretKey
    encaps : PublicKey → Coins → Key × Ciphertext
    decaps : SecretKey → Ciphertext → Key

  publicKey : Seed → PublicKey
  publicKey s = proj₁ (keygen s)

  secretKey : Seed → SecretKey
  secretKey s = proj₂ (keygen s)

  sentKey : Seed → Coins → Key
  sentKey s c = proj₁ (encaps (publicKey s) c)

  ciphertext : Seed → Coins → Ciphertext
  ciphertext s c = proj₂ (encaps (publicKey s) c)

  receivedKey : Seed → Coins → Key
  receivedKey s c = decaps (secretKey s) (ciphertext s c)

  Correct : Seed → Coins → Set
  Correct s c = receivedKey s c ≡ sentKey s c
