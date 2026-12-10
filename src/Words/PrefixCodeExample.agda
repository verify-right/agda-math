{-# OPTIONS --safe --without-K #-}
-- {0, 10, 11} is a prefix code over bits, so its concatenations parse uniquely.
module Words.PrefixCodeExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; concat)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Words.PrefixCode {A = Bool}

data C : List Bool → Set where
  c0 : C (false ∷ [])
  c10 : C (true ∷ false ∷ [])
  c11 : C (true ∷ true ∷ [])

code : PrefixCode C
code = record { nonempty = λ () ; no-prefix = no-prefix }
  where
  no-prefix : ∀ {u v} → C u → (v ≡ [] → _) → C (u Data.List.Base.++ v) → _
  no-prefix {v = []} _ v≢ _ = v≢ refl
  no-prefix {v = _ ∷ _} c0 _ ()
  no-prefix {v = _ ∷ _} c10 _ ()
  no-prefix {v = _ ∷ _} c11 _ ()
  import Data.List.Base

-- The only parse of 0 10 11 0 into codewords.
parse : ∀ {xs} → Data.List.Relation.Unary.All.All C xs →
  concat xs ≡ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [] →
  xs ≡ (false ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ (false ∷ []) ∷ []
parse cs e = prefix-code-injective code cs (c0 ∷ c10 ∷ c11 ∷ c0 ∷ []) e
  where import Data.List.Relation.Unary.All
