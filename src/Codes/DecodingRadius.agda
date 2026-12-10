{-# OPTIONS --safe --without-K #-}
-- A decoder that corrects t errors forces minimum distance above 2t.
--
-- Between two binary words at distance D there is, for every k, a word at
-- distance min(k, D) from the first and D - min(k, D) from the second
-- (`mid-left`, `mid-sum`): walk from x towards z, flipping the first k
-- disagreeing coordinates. If a decoder returns m on every word within
-- distance t of the codeword of m, and two codewords were at distance
-- at most 2t, the word t steps from one of them would decode to both
-- messages. Hence distinct messages have codewords at distance > 2t
-- (`decoder-distance`). This is the converse of
-- `Codes.UniqueDecoding.balls-disjoint`.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/BoundedDistanceDecoder.lean,
--   `IsBoundedDistanceDecoder.two_mul_floor_lt_hammingMinDist`,
--   `IsBoundedDistanceDecoder.vecMul_injective` (generalization: any
--   encoder, not only linear ones over ZMod 2; the radius is an arbitrary
--   t instead of ⌊δL⌋).
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes,
-- Ch. 1 §3, Theorem 2.
module Codes.DecodingRadius where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Negation.Core using (¬_)
open import Codes.Plotkin using (Word; dist; dist-comm)
open import Data.Sum.Base using (inj₁; inj₂)

-- Flip the first k coordinates where x and z disagree.
mid : ∀ {n} → ℕ → Word n → Word n → Word n
mid k [] [] = []
mid k (false ∷ x) (false ∷ z) = false ∷ mid k x z
mid k (true ∷ x) (true ∷ z) = true ∷ mid k x z
mid zero (a ∷ x) (b ∷ z) = a ∷ mid zero x z
mid (suc k) (a ∷ x) (b ∷ z) = b ∷ mid k x z

mid-left : ∀ {n} k (x z : Word n) → dist x (mid k x z) ≡ k ⊓ dist x z
mid-left k [] [] = sym (⊓-zeroʳ k)
mid-left k (false ∷ x) (false ∷ z) = mid-left k x z
mid-left k (true ∷ x) (true ∷ z) = mid-left k x z
mid-left zero (false ∷ x) (true ∷ z) = mid-left zero x z
mid-left zero (true ∷ x) (false ∷ z) = mid-left zero x z
mid-left (suc k) (false ∷ x) (true ∷ z) = cong suc (mid-left k x z)
mid-left (suc k) (true ∷ x) (false ∷ z) = cong suc (mid-left k x z)

mid-sum : ∀ {n} k (x z : Word n) → dist x (mid k x z) + dist (mid k x z) z ≡ dist x z
mid-sum k [] [] = refl
mid-sum k (false ∷ x) (false ∷ z) = mid-sum k x z
mid-sum k (true ∷ x) (true ∷ z) = mid-sum k x z
mid-sum zero (false ∷ x) (true ∷ z) = step (mid-sum zero x z)
  where step : ∀ {p q d} → p + q ≡ d → p + suc q ≡ suc d
        step {p} {q} e = trans (+-suc p q) (cong suc e)
mid-sum zero (true ∷ x) (false ∷ z) = step (mid-sum zero x z)
  where step : ∀ {p q d} → p + q ≡ d → p + suc q ≡ suc d
        step {p} {q} e = trans (+-suc p q) (cong suc e)
mid-sum (suc k) (false ∷ x) (true ∷ z) = cong suc (mid-sum k x z)
mid-sum (suc k) (true ∷ x) (false ∷ z) = cong suc (mid-sum k x z)

private
  -- If p = min(t, D), p + q = D and D ≤ 2t, then q ≤ t.
  remaining : ∀ {t D p q} → p ≡ t ⊓ D → p + q ≡ D → D ≤ t + t → q ≤ t
  remaining {t} {D} {p} {q} e s D≤ with ⊓-sel t D
  ... | inj₁ min≡t = +-cancelˡ-≤ t q t (subst (_≤ t + t) (sym (trans (cong (_+ q) (sym (trans e min≡t))) s)) D≤)
  ... | inj₂ min≡D = subst (_≤ t) (sym (+-cancelˡ-≡ D q 0 (trans (trans (cong (_+ q) (sym (trans e min≡D))) s) (sym (+-identityʳ D))))) z≤n

module _ {a} {M : Set a} {n} (t : ℕ) (enc : M → Word n) (dec : Word n → M)
  (corrects : ∀ m y → dist (enc m) y ≤ t → dec y ≡ m) where

  decoder-distance : ∀ m m′ → ¬ m ≡ m′ → 2 * t < dist (enc m) (enc m′)
  decoder-distance m m′ m≢m′ = ≰⇒> close⇒equal
    where
    D = dist (enc m) (enc m′)
    y = mid t (enc m) (enc m′)

    close⇒equal : ¬ D ≤ 2 * t
    close⇒equal D≤2t = m≢m′ (trans (sym (corrects m y near)) (corrects m′ y far))
      where
      near : dist (enc m) y ≤ t
      near = subst (_≤ t) (sym (mid-left t (enc m) (enc m′))) (m⊓n≤m t D)

      -- dist y c′ = D - min(t, D) ≤ t because D ≤ 2t.
      far : dist (enc m′) y ≤ t
      far = subst (_≤ t) (dist-comm y (enc m′))
        (remaining (mid-left t (enc m) (enc m′)) (mid-sum t (enc m) (enc m′))
          (subst (D ≤_) (cong (t +_) (+-identityʳ t)) D≤2t))

