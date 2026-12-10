{-# OPTIONS --safe --without-K #-}
-- The chessboard syndrome: one bit flip reaches every syndrome.
--
-- A board is a Boolean function τ on the 2ᵏ squares, indexed by 𝔽₂ᵏ. Its
-- syndrome is the XOR of the indices of the true squares (the syndrome of
-- τ for the binary Hamming code with parity-check columns all of 𝔽₂ᵏ).
-- Flipping square J adds J to the syndrome (`syndrome-flip`). Hence for
-- every board and target w, flipping J = syndrome τ ⊕ w gives syndrome w
-- (`reach`), and J is the only square that does (`reach-unique`).
-- Boards with syndrome 0 form a binary Hamming code (extended by the
-- square 0, whose flip leaves the syndrome unchanged); flipping the square
-- named by the syndrome corrects any single flip (`decode-correct`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/ChessboardSyndrome.lean,
--   `PaperLib.Coding.chessboardSyndrome`, `chessboardSyndrome_flipBit`,
--   `chessboardTargetIndex`, `chessboardSyndrome_flipBit_target`,
--   `eq_subsetBitVal_singleton_of_flipBit` (squares indexed by 𝔽₂ᵏ instead
--   of Fin 2ᵏ with binary expansions).
module Bits.Chessboard where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Bool.Properties using (xor-assoc; xor-same; xor-identityʳ)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality
open import Bits.Xor

syndrome : ∀ {k} → (Bits k → Bool) → Bits k
syndrome τ = ⨁ (λ x → when (τ x) x)

flip : ∀ {k} → (Bits k → Bool) → Bits k → Bits k → Bool
flip τ J x = τ x xor (x == J)

private
  when-xor : ∀ {m} a b (v : Bits m) → when (a xor b) v ≡ when a v ⊕ when b v
  when-xor false false v = sym (⊕-self zeros)
  when-xor false true v = sym (⊕-identityˡ v)
  when-xor true false v = sym (⊕-identityʳ v)
  when-xor true true v = sym (⊕-self v)

syndrome-flip : ∀ {k} (τ : Bits k → Bool) J → syndrome (flip τ J) ≡ syndrome τ ⊕ J
syndrome-flip {k} τ J = trans (⨁-cong {k} (λ x → when-xor (τ x) (x == J) x))
                   (trans (⨁-⊕ {k} _ _) (cong (syndrome τ ⊕_) (⨁-pick J (λ x → x))))

reach : ∀ {k} (τ : Bits k → Bool) w → syndrome (flip τ (syndrome τ ⊕ w)) ≡ w
reach τ w = trans (syndrome-flip τ _) (⊕-cancelˡ (syndrome τ) w)

reach-unique : ∀ {k} (τ : Bits k → Bool) {J J′} → syndrome (flip τ J) ≡ syndrome (flip τ J′) → J ≡ J′
reach-unique τ {J} {J′} e = begin
  J                                  ≡⟨ sym (⊕-cancelˡ (syndrome τ) J) ⟩
  syndrome τ ⊕ (syndrome τ ⊕ J)      ≡⟨ cong (syndrome τ ⊕_) (trans (sym (syndrome-flip τ J)) (trans e (syndrome-flip τ J′))) ⟩
  syndrome τ ⊕ (syndrome τ ⊕ J′)     ≡⟨ ⊕-cancelˡ (syndrome τ) J′ ⟩
  J′  ∎
  where open ≡-Reasoning

decode : ∀ {k} → (Bits k → Bool) → Bits k → Bool
decode r = flip r (syndrome r)

decode-correct : ∀ {k} (τ : Bits k → Bool) J → syndrome τ ≡ zeros → ∀ x → decode (flip τ J) x ≡ τ x
decode-correct τ J zero x = begin
  (τ x xor (x == J)) xor (x == syndrome (flip τ J))  ≡⟨ cong (λ s → (τ x xor (x == J)) xor (x == s)) s≡J ⟩
  (τ x xor (x == J)) xor (x == J)                    ≡⟨ xor-assoc (τ x) _ _ ⟩
  τ x xor ((x == J) xor (x == J))                    ≡⟨ cong (τ x xor_) (xor-same (x == J)) ⟩
  τ x xor false                                      ≡⟨ xor-identityʳ (τ x) ⟩
  τ x  ∎
  where
  open ≡-Reasoning
  s≡J : syndrome (flip τ J) ≡ J
  s≡J = trans (syndrome-flip τ J) (trans (cong (_⊕ J) zero) (⊕-identityˡ J))
