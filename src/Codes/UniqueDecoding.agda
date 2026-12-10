{-# OPTIONS --safe --without-K #-}
-- Unique decoding radius of binary codes.
--
-- Hamming distance satisfies the triangle inequality (`dist-triangle`).
-- Hence if two codewords are at distance at least d and 2t < d, no word is
-- within distance t of both (`balls-disjoint`): a received word with at
-- most t errors has a unique nearest codeword.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/ClassicalBounds/DistanceBounds.lean,
--   `InformationTheory.CodingBounds.pairwiseDisjoint_hammingBall_uniqueDecodingRadius`,
--   `unique_decoding_of_le_uniqueDecodingRadius` (binary alphabet; radius
--   given by 2t < d instead of t = ⌊(d − 1)/2⌋).
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes,
-- Ch. 1 §3, Theorem 2.
module Codes.UniqueDecoding where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Data.Empty using (⊥)
open import Codes.Plotkin using (Word; ind; dist; dist-comm)

private
  ind-triangle : ∀ a b c → ind (a xor c) ≤ ind (a xor b) + ind (b xor c)
  ind-triangle false false false = z≤n
  ind-triangle false false true = s≤s z≤n
  ind-triangle false true false = z≤n
  ind-triangle false true true = s≤s z≤n
  ind-triangle true false false = s≤s z≤n
  ind-triangle true false true = z≤n
  ind-triangle true true false = s≤s z≤n
  ind-triangle true true true = z≤n

dist-triangle : ∀ {n} (x y z : Word n) → dist x z ≤ dist x y + dist y z
dist-triangle [] [] [] = z≤n
dist-triangle (a ∷ x) (b ∷ y) (c ∷ z) = begin
  ind (a xor c) + dist x z                                  ≤⟨ +-mono-≤ (ind-triangle a b c) (dist-triangle x y z) ⟩
  (ind (a xor b) + ind (b xor c)) + (dist x y + dist y z)   ≡⟨ +-assoc (ind (a xor b)) _ _ ⟩
  ind (a xor b) + (ind (b xor c) + (dist x y + dist y z))   ≡⟨ cong (ind (a xor b) +_) (sym (+-assoc (ind (b xor c)) _ _)) ⟩
  ind (a xor b) + ((ind (b xor c) + dist x y) + dist y z)   ≡⟨ cong (λ t → ind (a xor b) + (t + dist y z)) (+-comm (ind (b xor c)) _) ⟩
  ind (a xor b) + ((dist x y + ind (b xor c)) + dist y z)   ≡⟨ cong (ind (a xor b) +_) (+-assoc (dist x y) _ _) ⟩
  ind (a xor b) + (dist x y + (ind (b xor c) + dist y z))   ≡⟨ sym (+-assoc (ind (a xor b)) _ _) ⟩
  (ind (a xor b) + dist x y) + (ind (b xor c) + dist y z)  ∎
  where open ≤-Reasoning

balls-disjoint : ∀ {n d t} {c₁ c₂ : Word n} → d ≤ dist c₁ c₂ → 2 * t < d →
  ∀ y → dist c₁ y ≤ t → dist c₂ y ≤ t → ⊥
balls-disjoint {d = d} {t} {c₁} {c₂} far small y e₁ e₂ = <⇒≱ small (begin
  d                          ≤⟨ far ⟩
  dist c₁ c₂                 ≤⟨ dist-triangle c₁ y c₂ ⟩
  dist c₁ y + dist y c₂      ≤⟨ +-mono-≤ e₁ (subst (_≤ t) (dist-comm c₂ y) e₂) ⟩
  t + t                      ≡⟨ cong (t +_) (sym (+-identityʳ t)) ⟩
  2 * t  ∎)
  where open ≤-Reasoning
