{-# OPTIONS --safe --without-K #-}

-- Tokens: resources are natural numbers combined by addition.  The
-- command "mint one token" has the frame property, so the triple
-- {exactly 2} mint {exactly 3} extends to any frame, e.g. one holding 5.
module Semantics.SeparationExample where

open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Nat.Properties using (+-comm; +-assoc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Semantics.Separation

Tokens : SepAlg _ _
Tokens = record
  { Res = ℕ
  ; _•_≃_ = λ a b c → a + b ≡ c
  ; ε = 0
  ; unitˡ = λ _ → refl
  ; unit-inv = λ e → e
  ; comm = λ {a} {b} e → trans (+-comm b a) e
  ; assoc = λ {a} {b} {ab} {d} j j′ → b + d , refl ,
      trans (sym (+-assoc a b d)) (trans (cong (_+ d) j) j′) }

open Logic Tokens

mint : Command _
mint s s′ = s′ ≡ suc s

mint-local : FrameProperty mint
mint-local {a} {f} j refl = suc a , refl , cong suc j

exactly : ℕ → Assert _
exactly n s = s ≡ n

two-three : Triple (exactly 2) mint (exactly 3)
two-three refl refl = refl

framed : Triple (exactly 2 ∗ exactly 5) mint (exactly 3 ∗ exactly 5)
framed = frame (exactly 5) mint-local two-three
