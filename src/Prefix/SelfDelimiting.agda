{-# OPTIONS --safe --without-K #-}
-- Self-delimiting codes: an encoder with a decoder that reads one
-- codeword from the front of any bit string and returns the rest.
--
-- From decode (encode a ++ r) = (a, r) (`Code.round-trip`):
--   * the code is prefix-free and injective (`prefix-free`, `injective`);
--   * concatenations of codewords decode term by term
--     (`decode-all`), so tuples are encoded by concatenation.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/EliasDelta.lean,
--   `PaperLib.InformationTheory.Coding.isPrefixFree_encodePrefixFreeTuple`,
--   `injective_encodePrefixFreeTuple` (here derived from a decoder instead
--   of assumed prefix-freeness).
module Prefix.SelfDelimiting where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; []; _∷_; _++_; concat; map; length)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality

Bits : Set
Bits = List Bool

record Code {a} (A : Set a) : Set a where
  field
    encode : A → Bits
    decode : Bits → Maybe (A × Bits)
    round-trip : ∀ x r → decode (encode x ++ r) ≡ just (x , r)

module _ {a} {A : Set a} (C : Code A) where
  open Code C

  private
    just-injective : ∀ {p q : A × Bits} → just p ≡ just q → p ≡ q
    just-injective refl = refl
    pair-injective : ∀ {x y : A} {r s : Bits} → (x , r) ≡ (y , s) → x ≡ y × r ≡ s
    pair-injective refl = refl , refl

  prefix-free : ∀ x y r → encode x ++ r ≡ encode y → x ≡ y × r ≡ []
  prefix-free x y r e = pair-injective (just-injective (begin
    just (x , r)             ≡⟨ sym (round-trip x r) ⟩
    decode (encode x ++ r)   ≡⟨ cong decode (trans e (sym (++-identityʳ (encode y)))) ⟩
    decode (encode y ++ [])  ≡⟨ round-trip y [] ⟩
    just (y , [])            ∎))
    where open ≡-Reasoning

  injective : ∀ x y → encode x ≡ encode y → x ≡ y
  injective x y e with prefix-free x y [] (trans (++-identityʳ (encode x)) e)
  ... | x≡y , _ = x≡y

  encode-all : List A → Bits
  encode-all xs = concat (map encode xs)

  decode-all : ℕ → Bits → Maybe (List A × Bits)
  decode-all zero bs = just ([] , bs)
  decode-all (suc n) bs = decode bs >>= λ (x , rest) →
    decode-all n rest >>= λ (xs , rest′) → just (x ∷ xs , rest′)

  round-trip-all : ∀ xs r → decode-all (length xs) (encode-all xs ++ r) ≡ just (xs , r)
  round-trip-all [] r = refl
  round-trip-all (x ∷ xs) r rewrite ++-assoc (encode x) (encode-all xs) r
                                  | round-trip x (encode-all xs ++ r)
                                  | round-trip-all xs r = refl
