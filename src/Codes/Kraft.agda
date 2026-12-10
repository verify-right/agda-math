{-# OPTIONS --safe --without-K #-}
-- Kraft's inequality for binary prefix codes.
--
-- Let C be a list of binary words, none a prefix of another (at distinct
-- positions), all of length at most L. Then Σ_{c ∈ C} 2^(L − |c|) ≤ 2^L
-- (`kraft`), that is, Σ 2^(−|c|) ≤ 1.
-- Proof by induction on L: either C = [ε], or no word is empty and C
-- splits by first bit into two prefix codes of words of length ≤ L − 1.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/SourceCoding/Core/KraftShannon.lean,
--   `kraftMcMillan_uniquelyDecodable_iff` (the direction from prefix-free
--   codes to Kraft's inequality, binary alphabet, scaled by 2^L to stay
--   in ℕ); PaperLib/InformationTheory/Coding/AlphabeticCode/Basic.lean,
--   `IsOrderPreservingCode.sum_one_div_pow_length_le_one`.
-- Reference: L. G. Kraft, "A device for quantizing, grouping, and coding
-- amplitude-modulated pulses", MS thesis, MIT (1949); T. M. Cover,
-- J. A. Thomas, Elements of Information Theory, 2nd ed., Theorem 5.2.1.
module Codes.Kraft where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

Word : Set
Word = List Bool

Prefix : Word → Word → Set
Prefix u v = ∃ λ s → u ++ s ≡ v

Incomparable : Word → Word → Set
Incomparable u v = ¬ Prefix u v × ¬ Prefix v u

PrefixCode : List Word → Set
PrefixCode = AllPairs Incomparable

Σ : List Word → (Word → ℕ) → ℕ
Σ [] f = 0
Σ (c ∷ C) f = f c + Σ C f

------------------------------------------------------------------------
-- Splitting by the first bit

part : Bool → List Word → List Word
part b [] = []
part b ([] ∷ C) = part b C
part false ((false ∷ t) ∷ C) = t ∷ part false C
part false ((true ∷ t) ∷ C) = part false C
part true ((false ∷ t) ∷ C) = part true C
part true ((true ∷ t) ∷ C) = t ∷ part true C

private
  Nonempty : Word → Set
  Nonempty w = ¬ w ≡ []

  -- Either C is [ε], or it has no empty word.
  nil-or : ∀ C → PrefixCode C → C ≡ [] ∷ [] ⊎ All Nonempty C
  nil-or [] _ = inj₂ []
  nil-or ([] ∷ []) _ = inj₁ refl
  nil-or ([] ∷ y ∷ C) ((inc ∷ _) ∷ _) with inc
  ... | ¬p , _ = ⊥-elim (¬p (y , refl))
  nil-or ((b ∷ t) ∷ C) (incs ∷ code) with nil-or C code
  ... | inj₂ ne = inj₂ ((λ ()) ∷ ne)
  nil-or ((b ∷ t) ∷ .([] ∷ [])) ((inc ∷ []) ∷ _) | inj₁ refl with inc
  ... | _ , ¬q = ⊥-elim (¬q ((b ∷ t) , refl))

  shift : Bool → Word → Word
  shift b t = b ∷ t

  -- Words of C with first bit b, incomparable with u, give tails
  -- incomparable with the tail of u.
  part-all : ∀ b {t} C → All (Incomparable (b ∷ t)) C → All (Incomparable t) (part b C)
  part-all b [] [] = []
  part-all b ([] ∷ C) (_ ∷ ps) = part-all b C ps
  part-all false ((false ∷ u) ∷ C) ((¬p , ¬q) ∷ ps) =
    ((λ (s , e) → ¬p (s , cong (false ∷_) e)) , (λ (s , e) → ¬q (s , cong (false ∷_) e))) ∷ part-all false C ps
  part-all false ((true ∷ u) ∷ C) (_ ∷ ps) = part-all false C ps
  part-all true ((false ∷ u) ∷ C) (_ ∷ ps) = part-all true C ps
  part-all true ((true ∷ u) ∷ C) ((¬p , ¬q) ∷ ps) =
    ((λ (s , e) → ¬p (s , cong (true ∷_) e)) , (λ (s , e) → ¬q (s , cong (true ∷_) e))) ∷ part-all true C ps

  part-code : ∀ b C → PrefixCode C → PrefixCode (part b C)
  part-code b [] _ = []
  part-code b ([] ∷ C) (_ ∷ code) = part-code b C code
  part-code false ((false ∷ t) ∷ C) (ps ∷ code) = part-all false C ps ∷ part-code false C code
  part-code false ((true ∷ t) ∷ C) (_ ∷ code) = part-code false C code
  part-code true ((false ∷ t) ∷ C) (_ ∷ code) = part-code true C code
  part-code true ((true ∷ t) ∷ C) (ps ∷ code) = part-all true C ps ∷ part-code true C code

  part-short : ∀ b {L} C → All (λ c → length c ≤ suc L) C → All (λ c → length c ≤ L) (part b C)
  part-short b [] [] = []
  part-short b ([] ∷ C) (_ ∷ ls) = part-short b C ls
  part-short false ((false ∷ t) ∷ C) (s≤s l ∷ ls) = l ∷ part-short false C ls
  part-short false ((true ∷ t) ∷ C) (_ ∷ ls) = part-short false C ls
  part-short true ((false ∷ t) ∷ C) (_ ∷ ls) = part-short true C ls
  part-short true ((true ∷ t) ∷ C) (s≤s l ∷ ls) = l ∷ part-short true C ls

  -- Without empty words, the Kraft sum splits by the first bit.
  split : ∀ L C → All Nonempty C →
    Σ C (λ c → 2 ^ (suc L ∸ length c)) ≡ Σ (part false C) (λ c → 2 ^ (L ∸ length c)) + Σ (part true C) (λ c → 2 ^ (L ∸ length c))
  split L [] [] = refl
  split L ([] ∷ C) (ne ∷ _) = ⊥-elim (ne refl)
  split L ((false ∷ t) ∷ C) (_ ∷ ne) = trans (cong (2 ^ (L ∸ length t) +_) (split L C ne))
    (sym (+-assoc (2 ^ (L ∸ length t)) (Σ (part false C) (λ c → 2 ^ (L ∸ length c))) (Σ (part true C) (λ c → 2 ^ (L ∸ length c)))))
  split L ((true ∷ t) ∷ C) (_ ∷ ne) = trans (cong (2 ^ (L ∸ length t) +_) (split L C ne))
    (arith (2 ^ (L ∸ length t)) (Σ (part false C) (λ c → 2 ^ (L ∸ length c))) (Σ (part true C) (λ c → 2 ^ (L ∸ length c))))
    where
    arith : ∀ x a b → x + (a + b) ≡ a + (x + b)
    arith = solve-∀

kraft : ∀ L C → PrefixCode C → All (λ c → length c ≤ L) C → Σ C (λ c → 2 ^ (L ∸ length c)) ≤ 2 ^ L
kraft zero [] _ _ = z≤n
kraft zero ([] ∷ []) _ _ = ≤-refl
kraft zero ([] ∷ y ∷ C) code (_ ∷ ls) with nil-or ([] ∷ y ∷ C) code
... | inj₁ ()
... | inj₂ (ne ∷ _) = ⊥-elim (ne refl)
kraft zero ((b ∷ t) ∷ C) _ (() ∷ _)
kraft (suc L) C code ls with nil-or C code
... | inj₁ refl = ≤-reflexive (+-identityʳ _)
... | inj₂ ne = begin
  Σ C (λ c → 2 ^ (suc L ∸ length c))                                          ≡⟨ split L C ne ⟩
  Σ (part false C) (λ c → 2 ^ (L ∸ length c)) + Σ (part true C) (λ c → 2 ^ (L ∸ length c))
    ≤⟨ +-mono-≤ (kraft L (part false C) (part-code false C code) (part-short false C ls))
                (kraft L (part true C) (part-code true C code) (part-short true C ls)) ⟩
  2 ^ L + 2 ^ L                                                                ≡⟨ cong (2 ^ L +_) (sym (+-identityʳ (2 ^ L))) ⟩
  2 ^ suc L  ∎
  where open ≤-Reasoning
