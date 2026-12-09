{-# OPTIONS --safe --without-K #-}
-- Elias γ and δ codes for positive integers.
--
-- A positive integer m is its binary expansion 1 b₁ … b_k; `Pos` stores
-- b₁ … b_k (most significant first), so every bit list is a positive
-- integer and value (bs) = 2ᵏ + Σ bᵢ 2^(k−i) (`value`).
--   γ(m) = 0ᵏ 1 b₁ … b_k                   (length 2k + 1, `length-gamma`)
--   δ(m) = γ(k + 1) b₁ … b_k               (length k + 2⌊log₂(k + 1)⌋ + 1)
-- Both are self-delimiting (`gamma`, `delta` : `Code Pos`), hence
-- prefix-free and injective by `Prefix.SelfDelimiting`.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/EliasDelta.lean,
--   `PaperLib.InformationTheory.Coding.eliasDelta`, `decodeEliasDelta`,
--   `decodeEliasDelta_eliasDelta`, `injOn_eliasDelta`,
--   `isPrefixFree_eliasDelta`, `length_eliasDelta` (stated there for
--   ℕ with Nat.log; here for binary expansions, so lengths are exact
--   without logarithms).
-- Reference: P. Elias, "Universal codeword sets and representations of the
-- integers", IEEE Trans. Inf. Theory 21 (1975), 194–203,
-- doi:10.1109/TIT.1975.1055349.
module Prefix.Elias where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length; replicate; reverse)
open import Data.List.Properties using (++-assoc; length-++; length-replicate; reverse-involutive)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
import Data.Maybe.Base as Maybe
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality
open import Prefix.SelfDelimiting

Pos : Set
Pos = List Bool

bit : Bool → ℕ
bit true = 1
bit false = 0

-- Value of 1 b₁ … b_k, read from the least significant end.
valueLSB : List Bool → ℕ
valueLSB [] = 1
valueLSB (b ∷ bs) = bit b + 2 * valueLSB bs

value : Pos → ℕ
value bs = valueLSB (reverse bs)

-- Successor on least-significant-first expansions.
inc : List Bool → List Bool
inc [] = false ∷ []
inc (false ∷ bs) = true ∷ bs
inc (true ∷ bs) = false ∷ inc bs

valueLSB-inc : ∀ bs → valueLSB (inc bs) ≡ suc (valueLSB bs)
valueLSB-inc [] = refl
valueLSB-inc (false ∷ bs) = refl
valueLSB-inc (true ∷ bs) rewrite valueLSB-inc bs | +-suc (valueLSB bs) (valueLSB bs + 0)
  | +-identityʳ (valueLSB bs) = refl

-- The positive integer n + 1.
fromℕLSB : ℕ → List Bool
fromℕLSB zero = []
fromℕLSB (suc n) = inc (fromℕLSB n)

pos : ℕ → Pos
pos n = reverse (fromℕLSB n)

value-pos : ∀ n → value (pos n) ≡ suc n
value-pos n = trans (cong valueLSB (reverse-involutive (fromℕLSB n))) (go n)
  where
  go : ∀ n → valueLSB (fromℕLSB n) ≡ suc n
  go zero = refl
  go (suc n) = trans (valueLSB-inc (fromℕLSB n)) (cong suc (go n))

------------------------------------------------------------------------
-- Splitting off a prefix of given length

split : ℕ → List Bool → Maybe (List Bool × List Bool)
split zero xs = just ([] , xs)
split (suc n) [] = nothing
split (suc n) (x ∷ xs) = Maybe.map (λ (a , b) → (x ∷ a , b)) (split n xs)

split-++ : ∀ a r → split (length a) (a ++ r) ≡ just (a , r)
split-++ [] r = refl
split-++ (x ∷ a) r rewrite split-++ a r = refl

------------------------------------------------------------------------
-- Elias γ

encodeγ : Pos → List Bool
encodeγ bs = replicate (length bs) false ++ true ∷ bs

-- Count leading zeros, skip the 1, read that many bits.
decodeγ-from : ℕ → List Bool → Maybe (Pos × List Bool)
decodeγ-from k [] = nothing
decodeγ-from k (false ∷ xs) = decodeγ-from (suc k) xs
decodeγ-from k (true ∷ xs) = split k xs

decodeγ : List Bool → Maybe (Pos × List Bool)
decodeγ = decodeγ-from 0

private
  zeros-then-one : ∀ k n xs → decodeγ-from k (replicate n false ++ true ∷ xs) ≡ split (k + n) xs
  zeros-then-one k zero xs = cong (λ m → split m xs) (sym (+-identityʳ k))
  zeros-then-one k (suc n) xs = trans (zeros-then-one (suc k) n xs) (cong (λ m → split m xs) (sym (+-suc k n)))

gamma : Code Pos
gamma = record
  { encode = encodeγ ; decode = decodeγ
  ; round-trip = λ bs r → begin
      decodeγ ((replicate (length bs) false ++ true ∷ bs) ++ r)  ≡⟨ cong decodeγ (++-assoc (replicate (length bs) false) (true ∷ bs) r) ⟩
      decodeγ (replicate (length bs) false ++ true ∷ (bs ++ r))  ≡⟨ zeros-then-one 0 (length bs) (bs ++ r) ⟩
      split (length bs) (bs ++ r)                                ≡⟨ split-++ bs r ⟩
      just (bs , r)                                              ∎ }
  where open ≡-Reasoning

length-gamma : ∀ bs → length (encodeγ bs) ≡ suc (2 * length bs)
length-gamma bs rewrite length-++ (replicate (length bs) false) {true ∷ bs}
                      | length-replicate (length bs) {false}
                      | +-identityʳ (length bs) = +-suc (length bs) (length bs)

------------------------------------------------------------------------
-- Elias δ

encodeδ : Pos → List Bool
encodeδ bs = encodeγ (pos (length bs)) ++ bs

decodeδ : List Bool → Maybe (Pos × List Bool)
decodeδ xs = decodeγ xs >>= λ (len , rest) → split (value len ∸ 1) rest

delta : Code Pos
delta = record
  { encode = encodeδ ; decode = decodeδ
  ; round-trip = λ bs r → begin
      decodeδ ((encodeγ (pos (length bs)) ++ bs) ++ r)
        ≡⟨ cong decodeδ (++-assoc (encodeγ (pos (length bs))) bs r) ⟩
      decodeδ (encodeγ (pos (length bs)) ++ (bs ++ r))
        ≡⟨ cong (_>>= λ (len , rest) → split (value len ∸ 1) rest) (Code.round-trip gamma (pos (length bs)) (bs ++ r)) ⟩
      split (value (pos (length bs)) ∸ 1) (bs ++ r)
        ≡⟨ cong (λ m → split (m ∸ 1) (bs ++ r)) (value-pos (length bs)) ⟩
      split (length bs) (bs ++ r)
        ≡⟨ split-++ bs r ⟩
      just (bs , r)  ∎ }
  where open ≡-Reasoning

length-delta : ∀ bs → length (encodeδ bs) ≡ suc (2 * length (pos (length bs))) + length bs
length-delta bs = trans (length-++ (encodeγ (pos (length bs)))) (cong (_+ length bs) (length-gamma (pos (length bs))))
