{-# OPTIONS --safe --without-K #-}
-- The Singleton bound for binary codes.
--
-- A list of M words of length k + m whose entries at distinct positions
-- are at Hamming distance at least m + 1 has M ≤ 2ᵏ (`singleton`); that is,
-- M ≤ 2^(n − d + 1) for length n and distance d ≥ 1.
-- Proof: two such words already differ on the first k coordinates, because
-- the last m coordinates contribute at most m to their distance
-- (`front-distinct`); and pairwise distinct words of length k number at
-- most 2ᵏ (`distinct-bound`), by splitting on the first bit.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/ClassicalBounds/DistanceBounds.lean,
--   `InformationTheory.CodingBounds.singleton_bound_of_pairwise_dist`
--   (specialized to the binary alphabet; n − d + 1 written as k).
-- Reference: R. C. Singleton, "Maximum distance q-nary codes", IEEE Trans.
-- Inf. Theory 10 (1964), 116–118, doi:10.1109/TIT.1964.1053661.
module Codes.Singleton where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
open import Codes.Plotkin using (Word; ind; dist; Far; dist-self)

------------------------------------------------------------------------
-- Pigeonhole for binary words

-- Tails of the words with first bit b.
part : ∀ {k} → Bool → List (Word (suc k)) → List (Word k)
part b [] = []
part false ((false ∷ t) ∷ C) = t ∷ part false C
part false ((true ∷ t) ∷ C) = part false C
part true ((false ∷ t) ∷ C) = part true C
part true ((true ∷ t) ∷ C) = t ∷ part true C

length-part : ∀ {k} (C : List (Word (suc k))) → length C ≡ length (part false C) + length (part true C)
length-part [] = refl
length-part ((false ∷ t) ∷ C) = cong suc (length-part C)
length-part ((true ∷ t) ∷ C) = trans (cong suc (length-part C)) (sym (+-suc _ _))

private
  Distinct : ∀ {k} → List (Word k) → Set
  Distinct = AllPairs (λ x y → ¬ x ≡ y)

  part-all : ∀ {k} b {t : Word k} (C : List (Word (suc k))) →
    All (λ y → ¬ (b ∷ t) ≡ y) C → All (λ y → ¬ t ≡ y) (part b C)
  part-all b [] [] = []
  part-all false ((false ∷ u) ∷ C) (ne ∷ ps) = (λ e → ne (cong (false ∷_) e)) ∷ part-all false C ps
  part-all false ((true ∷ u) ∷ C) (_ ∷ ps) = part-all false C ps
  part-all true ((false ∷ u) ∷ C) (_ ∷ ps) = part-all true C ps
  part-all true ((true ∷ u) ∷ C) (ne ∷ ps) = (λ e → ne (cong (true ∷_) e)) ∷ part-all true C ps

  part-distinct : ∀ {k} b (C : List (Word (suc k))) → Distinct C → Distinct (part b C)
  part-distinct b [] [] = []
  part-distinct false ((false ∷ t) ∷ C) (ps ∷ d) = part-all false C ps ∷ part-distinct false C d
  part-distinct false ((true ∷ t) ∷ C) (_ ∷ d) = part-distinct false C d
  part-distinct true ((false ∷ t) ∷ C) (_ ∷ d) = part-distinct true C d
  part-distinct true ((true ∷ t) ∷ C) (ps ∷ d) = part-all true C ps ∷ part-distinct true C d

distinct-bound : ∀ {k} (C : List (Word k)) → AllPairs (λ x y → ¬ x ≡ y) C → length C ≤ 2 ^ k
distinct-bound {zero} [] _ = z≤n
distinct-bound {zero} ([] ∷ []) _ = s≤s z≤n
distinct-bound {zero} ([] ∷ [] ∷ C) ((ne ∷ _) ∷ _) = ⊥-elim (ne refl)
distinct-bound {suc k} C d = begin
  length C                                          ≡⟨ length-part C ⟩
  length (part false C) + length (part true C)      ≤⟨ +-mono-≤ (distinct-bound _ (part-distinct false C d))
                                                                 (distinct-bound _ (part-distinct true C d)) ⟩
  2 ^ k + 2 ^ k                                     ≡⟨ cong (2 ^ k +_) (sym (+-identityʳ (2 ^ k))) ⟩
  2 ^ suc k  ∎
  where open ≤-Reasoning

------------------------------------------------------------------------
-- Puncturing

front : ∀ k {m} → Word (k + m) → Word k
front zero x = []
front (suc k) (b ∷ x) = b ∷ front k x

back : ∀ k {m} → Word (k + m) → Word m
back zero x = x
back (suc k) (b ∷ x) = back k x

dist-split : ∀ k {m} (x y : Word (k + m)) → dist x y ≡ dist (front k x) (front k y) + dist (back k x) (back k y)
dist-split zero x y = refl
dist-split (suc k) (a ∷ x) (b ∷ y) = trans (cong (ind (a xor b) +_) (dist-split k x y)) (sym (+-assoc (ind (a xor b)) _ _))

dist-≤ : ∀ {m} (x y : Word m) → dist x y ≤ m
dist-≤ [] [] = z≤n
dist-≤ (a ∷ x) (b ∷ y) = +-mono-≤ (bit (a xor b)) (dist-≤ x y)
  where
  bit : ∀ c → ind c ≤ 1
  bit true = s≤s z≤n
  bit false = z≤n

front-distinct : ∀ k {m} {x y : Word (k + m)} → Far (suc m) x y → ¬ front k x ≡ front k y
front-distinct k {m} {x} {y} far e = <⇒≱ far (begin
  dist x y                                              ≡⟨ dist-split k x y ⟩
  dist (front k x) (front k y) + dist (back k x) (back k y)  ≡⟨ cong (λ f → dist f (front k y) + dist (back k x) (back k y)) e ⟩
  dist (front k y) (front k y) + dist (back k x) (back k y)  ≡⟨ cong (_+ dist (back k x) (back k y)) (dist-self (front k y)) ⟩
  dist (back k x) (back k y)                            ≤⟨ dist-≤ (back k x) (back k y) ⟩
  m  ∎)
  where open ≤-Reasoning

private
  front-pairs : ∀ k {m} {C : List (Word (k + m))} → AllPairs (Far (suc m)) C →
    AllPairs (λ x y → ¬ x ≡ y) (map (front k) C)
  front-pairs k [] = []
  front-pairs k (ps ∷ rest) = all-map ps ∷ front-pairs k rest
    where
    all-map : ∀ {x} {C} → All (Far (suc _) x) C → All (λ y → ¬ front k x ≡ y) (map (front k) C)
    all-map [] = []
    all-map (p ∷ ps) = front-distinct k p ∷ all-map ps

singleton : ∀ k {m} {C : List (Word (k + m))} → AllPairs (Far (suc m)) C → length C ≤ 2 ^ k
singleton k {C = C} far = subst (_≤ 2 ^ k) (length-map (front k) C) (distinct-bound _ (front-pairs k far))
  where open import Data.List.Properties using (length-map)
