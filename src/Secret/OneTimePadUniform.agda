{-# OPTIONS --safe --without-K #-}
-- Distributional perfect secrecy of the one-time pad.
--
-- Over a finite abelian group G = Fin N, encrypt m with key k as k + m.
-- For every message m and ciphertext c exactly one key works:
--   #{k : k + m = c} = 1                                      (`keys`),
-- so with a uniform key, P(C = c | M = m) = 1/N for all m, c: the
-- ciphertext is uniform and independent of the message, which is Shannon's
-- perfect secrecy. `Secret.PerfectSecrecy.OneTimePad` proves the
-- possibilistic form (one key per (m, c)) for any group.
-- Reference: C. E. Shannon, "Communication theory of secrecy systems",
-- Bell System Technical Journal 28 (1949), §10 (perfect secrecy).
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Secret.OneTimePadUniform {N : ℕ} (G : Group N) where

open import Data.Nat.Base using (_*_)
open import Data.Nat.Properties using (+-0-commutativeMonoid; +-*-commutativeSemiring; *-identityʳ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-cong-≋)
open import Combinatorics.IndependentDraws +-*-commutativeSemiring using (delta)
open import Counting.Finite using (does-⇔)
open import Counting.FreeOrbits using ([_])

open Group G using (_∙_; neg; assoc; inverseʳ; inverseˡ; identityʳ)

-- The unique key c − m.
key : Fin N → Fin N → Fin N
key m c = c ∙ neg m

private
  -- k + m = c ⟺ k = c − m.
  forward : ∀ {k m c} → k ∙ m ≡ c → k ≡ key m c
  forward {k} {m} refl = sym (trans (assoc k m (neg m)) (trans (cong (k ∙_) (inverseʳ m)) (identityʳ k)))

  backward : ∀ {k m c} → k ≡ key m c → k ∙ m ≡ c
  backward {m = m} {c} refl = trans (assoc c (neg m) m) (trans (cong (c ∙_) (inverseˡ m)) (identityʳ c))

keys : ∀ m c → sum (λ k → [ does (k ∙ m ≟ c) ]) ≡ 1
keys m c = trans (sum-cong-≋ {N} (λ k → trans (cong [_] (does-⇔ forward backward (k ∙ m ≟ c) (k ≟ key m c))) (sym (*-identityʳ _))))
  (delta (key m c) (λ _ → 1))

-- The count does not depend on the message: equal for any two messages.
indistinguishable : ∀ m m′ c → sum (λ k → [ does (k ∙ m ≟ c) ]) ≡ sum (λ k → [ does (k ∙ m′ ≟ c) ])
indistinguishable m m′ c = trans (keys m c) (sym (keys m′ c))
