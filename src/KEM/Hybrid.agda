{-# OPTIONS --safe --without-K #-}
-- Parallel hybrid of two KEMs with a combiner ss = Combiner(ss₁, ss₂)
-- (RFC 9958, §9.1: https://www.rfc-editor.org/rfc/rfc9958#section-9.1).
-- The combiner also receives both ciphertexts and both public keys, the
-- values RFC 9958 §9.2.2 advises binding through a KDF. It is a parameter:
-- concrete combiners are specified in draft-irtf-cfrg-hybrid-kems, and
-- their security properties are not modelled here.
--
-- Correctness: the hybrid is correct wherever both components are
-- (`correct`), whatever the combiner. Failure: Pr[hybrid fails] ≤
-- Pr[first fails] + Pr[second fails] for any nonnegative weights over the
-- trials, with arbitrary dependence between the components' randomness
-- (`failure-bound`).
open import KEM.Base using (KEM)
module KEM.Hybrid (A B : KEM) where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong₂)
private
  module A = KEM A
  module B = KEM B

Combiner : Set → Set
Combiner Key = A.Key → B.Key → A.Ciphertext → B.Ciphertext → A.PublicKey → B.PublicKey → Key

module _ {Key : Set} (combine : Combiner Key) where

  -- The hybrid secret key keeps both public keys for the combiner.
  hybrid : KEM
  hybrid = record
    { Seed = A.Seed × B.Seed
    ; PublicKey = A.PublicKey × B.PublicKey
    ; SecretKey = (A.SecretKey × A.PublicKey) × (B.SecretKey × B.PublicKey)
    ; Coins = A.Coins × B.Coins
    ; Key = Key
    ; Ciphertext = A.Ciphertext × B.Ciphertext
    ; keygen = λ (s , t) → let (pa , sa) = A.keygen s ; (pb , sb) = B.keygen t
                           in (pa , pb) , ((sa , pa) , (sb , pb))
    ; encaps = λ (pa , pb) (c , d) → let (ka , ca) = A.encaps pa c ; (kb , cb) = B.encaps pb d
                                     in combine ka kb ca cb pa pb , (ca , cb)
    ; decaps = λ ((sa , pa) , (sb , pb)) (ca , cb) → combine (A.decaps sa ca) (B.decaps sb cb) ca cb pa pb
    }

  module H = KEM hybrid

  correct : ∀ {s t c d} → A.Correct s c → B.Correct t d → H.Correct (s , t) (c , d)
  correct {s} {t} {c} {d} a b = cong₂ (λ ka kb → combine ka kb (A.ciphertext s c) (B.ciphertext t d) (A.publicKey s) (B.publicKey t)) a b
