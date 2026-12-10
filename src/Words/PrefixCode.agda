{-# OPTIONS --safe --without-K #-}
-- Prefix codes, suffix codes and overlap-free sets of words.
--
-- A set C of words (a predicate on lists) is a prefix code when the empty
-- word is not in C and no word of C is a proper prefix of another. Results:
--   * prefixes are comparable: x ++ r = y ++ r′ implies that one of x, y
--     is a prefix of the other (`comparable`);
--   * a prefix code is a code: concatenation is injective on lists of
--     codewords (`prefix-code-injective`);
--   * an overlap-free set without the empty word is both a prefix and a
--     suffix code (`overlap-free-prefix`, `overlap-free-suffix`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/GroupTheory/Semigroup/SpecialMonoid.lean,
--   `FreeMonoid.IsPrefixCode`, `FreeMonoid.IsSuffixCode`,
--   `FreeMonoid.IsOverlapFree`, `FreeMonoid.isBiprefixCode_of_isOverlapFree`,
--   `FreeMonoid.bijective_lift_of_isPrefixCode` (injectivity half; lists of
--   codewords instead of the free monoid on C).
-- Reference: J. Berstel, D. Perrin, C. Reutenauer, Codes and Automata
-- (2010), Proposition 2.1.9 (prefix sets are codes).
module Words.PrefixCode {a} {A : Set a} where

open import Level using (_⊔_)
import Data.Empty
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat)
open import Data.List.Properties using (++-identityʳ; ++-assoc; ++-cancelˡ; ∷-injective)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)

Word : Set a
Word = List A

record PrefixCode {p} (C : Word → Set p) : Set (a ⊔ p) where
  field
    nonempty : ¬ C []
    no-prefix : ∀ {u v} → C u → ¬ v ≡ [] → ¬ C (u ++ v)

record SuffixCode {p} (C : Word → Set p) : Set (a ⊔ p) where
  field
    nonempty : ¬ C []
    no-suffix : ∀ {u v} → C u → ¬ v ≡ [] → ¬ C (v ++ u)

comparable : ∀ (x r y r′ : Word) → x ++ r ≡ y ++ r′ → (∃ λ s → y ≡ x ++ s) ⊎ (∃ λ s → x ≡ y ++ s)
comparable [] r y r′ e = inj₁ (y , refl)
comparable (x ∷ xs) r [] r′ e = inj₂ (x ∷ xs , refl)
comparable (x ∷ xs) r (y ∷ ys) r′ e with ∷-injective e
... | refl , e′ with comparable xs r ys r′ e′
...   | inj₁ (s , ys≡) = inj₁ (s , cong (x ∷_) ys≡)
...   | inj₂ (s , xs≡) = inj₂ (s , cong (x ∷_) xs≡)

module _ {p} {C : Word → Set p} (code : PrefixCode C) where
  open PrefixCode code

  private
    -- A codeword that is a prefix of a codeword is that codeword.
    prefix-equal : ∀ {x y s} → C x → C y → y ≡ x ++ s → x ≡ y
    prefix-equal {x} {s = []} cx cy e = sym (trans e (++-identityʳ x))
    prefix-equal {x} {s = c ∷ s} cx cy refl = ⊥-elim (no-prefix cx (λ ()) cy)

    nil-concat : ∀ {y ys} → C y → [] ≡ y ++ concat ys → Data.Empty.⊥
    nil-concat {[]} cy e = nonempty cy
    nil-concat {_ ∷ _} cy ()

  prefix-code-injective : ∀ {xs ys} → All C xs → All C ys → concat xs ≡ concat ys → xs ≡ ys
  prefix-code-injective [] [] e = refl
  prefix-code-injective {ys = y ∷ ys} [] (cy ∷ _) e = ⊥-elim (nil-concat {ys = ys} cy e)
  prefix-code-injective {xs = x ∷ xs} (cx ∷ _) [] e = ⊥-elim (nil-concat {ys = xs} cx (sym e))
  prefix-code-injective {x ∷ xs} {y ∷ ys} (cx ∷ cxs) (cy ∷ cys) e with comparable x (concat xs) y (concat ys) e
  ... | inj₁ (s , y≡) with prefix-equal cx cy y≡
  ...   | refl = cong (x ∷_) (prefix-code-injective cxs cys (++-cancelˡ x (concat xs) (concat ys) e))
  prefix-code-injective {x ∷ xs} {y ∷ ys} (cx ∷ cxs) (cy ∷ cys) e | inj₂ (s , x≡) with prefix-equal cy cx x≡
  ...   | refl = cong (y ∷_) (prefix-code-injective cxs cys (++-cancelˡ y (concat xs) (concat ys) e))

------------------------------------------------------------------------
-- Overlap-free sets

-- No nonempty word is a suffix of one member and a prefix of another,
-- unless both members equal it.
OverlapFree : ∀ {p} → (Word → Set p) → Set (a ⊔ p)
OverlapFree C = ∀ {w₁ w₂} a b c → C w₁ → C w₂ → w₁ ≡ a ++ b → w₂ ≡ b ++ c → ¬ b ≡ [] → a ≡ [] × c ≡ []

module _ {p} {C : Word → Set p} (nonempty : ¬ C []) (free : OverlapFree C) where

  private
    nonempty′ : ∀ {u} → C u → ¬ u ≡ []
    nonempty′ cu refl = nonempty cu

  overlap-free-prefix : PrefixCode C
  overlap-free-prefix = record
    { nonempty = nonempty
    ; no-prefix = λ {u} {v} cu v≢ cuv → v≢ (proj₂′ (free [] u v cu cuv refl refl (nonempty′ cu)))
    }
    where
    proj₂′ : ∀ {P Q : Set a} → P × Q → Q
    proj₂′ (_ , q) = q

  overlap-free-suffix : SuffixCode C
  overlap-free-suffix = record
    { nonempty = nonempty
    ; no-suffix = λ {u} {v} cu v≢ cvu → v≢ (proj₁′ (free v u [] cvu cu refl (sym (++-identityʳ u)) (nonempty′ cu)))
    }
    where
    proj₁′ : ∀ {P Q : Set a} → P × Q → P
    proj₁′ (p , _) = p
