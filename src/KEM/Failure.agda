{-# OPTIONS --safe --without-K #-}
-- Decapsulation-failure mass of a KEM over finitely many weighted trials,
-- for weights in any ordered commutative semiring (ℕ counts, ℚ gives
-- probabilities). No independence between trials or components is assumed.
open import Algebra.Bundles using (CommutativeSemiring)
module KEM.Failure {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Bool.Base using (Bool; true; false; not; _∨_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Data.Empty using (⊥-elim)
open import Probability.Weights R using (Weights; Pr)
open import Probability.Order R using (Ordered; module Properties)
open import KEM.Base using (KEM)
import KEM.Hybrid as Hybrid

module _ (K : KEM) (_≟_ : DecidableEquality (KEM.Key K)) where
  open KEM K

  -- Does decapsulation fail at (seed, coins)?
  fails : Seed → Coins → Bool
  fails s c = not (does (receivedKey s c ≟ sentKey s c))

  fails-false : ∀ s c → fails s c ≡ false → Correct s c
  fails-false s c e with receivedKey s c ≟ sentKey s c
  ... | yes ok = ok

  correct-fails : ∀ s c → Correct s c → fails s c ≡ false
  correct-fails s c ok with receivedKey s c ≟ sentKey s c
  ... | yes _ = refl
  ... | no ¬ok = ⊥-elim (¬ok ok)

module Bounds {ℓ′} (O : Ordered ℓ′) where
  open Ordered O
  open Properties O
  open CommutativeSemiring R using (_+_)

  -- If the KEM is correct outside an event `bad`, failure is bounded by bad.
  failure-bound : ∀ (K : KEM) (_≟_ : DecidableEquality (KEM.Key K)) {z} {w : Weights z} → Nonneg w →
    (seed : Fin z → KEM.Seed K) (coins : Fin z → KEM.Coins K) (bad : Fin z → Bool) →
    (∀ i → bad i ≡ false → KEM.Correct K (seed i) (coins i)) →
    Pr w (λ i → fails K _≟_ (seed i) (coins i)) ≤ Pr w bad
  failure-bound K _≟_ nn seed coins bad good = Pr-mono nn included
    where
    included : ∀ i → fails K _≟_ (seed i) (coins i) ≡ true → bad i ≡ true
    included i f with bad i in b
    ... | true = refl
    ... | false with () ← trans (sym f) (correct-fails K _≟_ (seed i) (coins i) (good i b))

  -- Pr[hybrid fails] ≤ Pr[A fails] + Pr[B fails], for every combiner.
  hybrid-failure : ∀ (A B : KEM) (_≟A_ : DecidableEquality (KEM.Key A)) (_≟B_ : DecidableEquality (KEM.Key B))
    {Key} (combine : Hybrid.Combiner A B Key) (_≟_ : DecidableEquality Key) {z} {w : Weights z} → Nonneg w →
    (seed : Fin z → KEM.Seed A) (seed′ : Fin z → KEM.Seed B) (coins : Fin z → KEM.Coins A) (coins′ : Fin z → KEM.Coins B) →
    Pr w (λ i → fails (Hybrid.hybrid A B combine) _≟_ (seed i , seed′ i) (coins i , coins′ i))
      ≤ Pr w (λ i → fails A _≟A_ (seed i) (coins i)) + Pr w (λ i → fails B _≟B_ (seed′ i) (coins′ i))
  hybrid-failure A B _≟A_ _≟B_ combine _≟_ nn seed seed′ coins coins′ =
    ≤-trans (failure-bound (Hybrid.hybrid A B combine) _≟_ nn _ _ either both) (union-bound (λ i → fails A _≟A_ (seed i) (coins i)) (λ i → fails B _≟B_ (seed′ i) (coins′ i)) nn)
    where
    either = λ i → fails A _≟A_ (seed i) (coins i) ∨ fails B _≟B_ (seed′ i) (coins′ i)
    both : ∀ i → either i ≡ false → KEM.Correct (Hybrid.hybrid A B combine) (seed i , seed′ i) (coins i , coins′ i)
    both i e with fails A _≟A_ (seed i) (coins i) in fa | fails B _≟B_ (seed′ i) (coins′ i) in fb
    ... | false | false = Hybrid.correct A B combine (fails-false A _≟A_ _ _ fa) (fails-false B _≟B_ _ _ fb)
