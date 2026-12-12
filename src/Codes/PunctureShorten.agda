{-# OPTIONS --safe --without-K #-}
-- Puncturing and shortening binary codes.
--
-- Puncturing deletes the last m coordinates. If a code has minimum
-- distance d + m, the punctured words still have distance at least d
-- (`puncture`), because the deleted coordinates contribute at most m; for
-- d ≥ 1 the words stay distinct, so the code keeps its size.
-- Shortening keeps the words with first bit b and deletes that bit
-- (`Codes.Singleton.part`). Distances are unchanged (`shorten`), and one
-- of the two shortened codes keeps at least half the words
-- (`shorten-half`).
-- Reference: MacWilliams–Sloane, Ch. 1 (constructing new codes from old).
module Codes.PunctureShorten where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (_∷_)
open import Relation.Binary.PropositionalEquality
open import Codes.Plotkin using (Word; Far; dist)
open import Codes.Singleton using (part; length-part; front; back; dist-split; dist-≤)

puncture-pair : ∀ k {m d} {x y : Word (k + m)} → Far (d + m) x y → Far d (front k x) (front k y)
puncture-pair k {m} {d} {x} {y} far = +-cancelʳ-≤ m d _ (begin
  d + m                                                   ≤⟨ far ⟩
  dist x y                                                ≡⟨ dist-split k x y ⟩
  dist (front k x) (front k y) + dist (back k x) (back k y)
    ≤⟨ +-monoʳ-≤ (dist (front k x) (front k y)) (dist-≤ (back k x) (back k y)) ⟩
  dist (front k x) (front k y) + m ∎)
  where open ≤-Reasoning

puncture : ∀ k {m d} {C : List (Word (k + m))} → AllPairs (Far (d + m)) C → AllPairs (Far d) (map (front k) C)
puncture k [] = []
puncture k (ps ∷ qs) = map⁺ (All.map (puncture-pair k) ps) ∷ puncture k qs

private
  part-all : ∀ {k d} b {t : Word k} (C : List (Word (suc k))) →
    All (Far d (b ∷ t)) C → All (Far d t) (part b C)
  part-all b [] [] = []
  part-all false ((false ∷ u) ∷ C) (p ∷ ps) = p ∷ part-all false C ps
  part-all false ((true ∷ u) ∷ C) (_ ∷ ps) = part-all false C ps
  part-all true ((false ∷ u) ∷ C) (_ ∷ ps) = part-all true C ps
  part-all true ((true ∷ u) ∷ C) (p ∷ ps) = p ∷ part-all true C ps

shorten : ∀ {k d} b (C : List (Word (suc k))) → AllPairs (Far d) C → AllPairs (Far d) (part b C)
shorten b [] [] = []
shorten false ((false ∷ t) ∷ C) (ps ∷ qs) = part-all false C ps ∷ shorten false C qs
shorten false ((true ∷ t) ∷ C) (_ ∷ qs) = shorten false C qs
shorten true ((false ∷ t) ∷ C) (_ ∷ qs) = shorten true C qs
shorten true ((true ∷ t) ∷ C) (ps ∷ qs) = part-all true C ps ∷ shorten true C qs

shorten-half : ∀ {k} (C : List (Word (suc k))) → ∃ λ b → length C ≤ 2 * length (part b C)
shorten-half C with ≤-total (length (part false C)) (length (part true C))
... | inj₁ le = true , (begin
  length C          ≡⟨ length-part C ⟩
  f + t             ≤⟨ +-monoˡ-≤ t le ⟩
  t + t             ≡⟨ cong (t +_) (sym (+-identityʳ t)) ⟩
  2 * t ∎)
  where
  open ≤-Reasoning
  f t : ℕ
  f = length (part false C)
  t = length (part true C)
... | inj₂ le = false , (begin
  length C          ≡⟨ length-part C ⟩
  f + t             ≤⟨ +-monoʳ-≤ f le ⟩
  f + f             ≡⟨ cong (f +_) (sym (+-identityʳ f)) ⟩
  2 * f ∎)
  where
  open ≤-Reasoning
  f t : ℕ
  f = length (part false C)
  t = length (part true C)
