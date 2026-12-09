{-# OPTIONS --safe --without-K #-}
-- Ranking and unranking of constant-weight words (the combinatorial number
-- system in lexicographic order).
--
-- A word of length n and weight k is a list of n bits with k ones, i.e. a
-- k-subset of {0, …, n − 1}. With C the binomial coefficient,
--   unrank n k r : the r-th word in lexicographic order with 1 < 0,
--   rank w       : its position.
-- At each position, the C(n − 1, k − 1) words starting with 1 come first.
-- Results, for k ≤ n and r < C(n, k):
--   length (unrank n k r) = n, ones (unrank n k r) = k   (`length-unrank`, `ones-unrank`),
--   rank (unrank n k r) = r                               (`rank-unrank`),
-- and for every word w:
--   rank w < C(|w|, ones w), unrank |w| (ones w) (rank w) = w
--   (`rank<`, `unrank-rank`).
-- So unrank is a bijection from {0, …, C(n, k) − 1} to weight-k words of
-- length n.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/SubsetUnranking.lean,
--   `PaperLib.InformationTheory.Coding.unrankSubsetAux` (the recursive
--   specification), `unrankSubset_length`, `card_listToFinsetFin_unrankSubset`,
--   `listToFinsetFin_unrankSubset_inj`, `unrankSubsetEquiv`. Here words are
--   bit lists; the explicit inverse `rank` replaces the Finset equivalence.
-- Reference: D. E. Knuth, TAOCP vol. 4A (2011), §7.2.1.3.
module Combinatorics.SubsetRank where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality

-- Pascal's triangle.
C : ℕ → ℕ → ℕ
C n zero = 1
C zero (suc k) = 0
C (suc n) (suc k) = C n k + C n (suc k)

C-empty : ∀ {n k} → n < k → C n k ≡ 0
C-empty {zero} {suc k} _ = refl
C-empty {suc n} {suc k} (s≤s n<k) = cong₂ _+_ (C-empty n<k) (C-empty (m<n⇒m<1+n n<k))

C-pos⇒≤ : ∀ {n k} → 0 < C n k → k ≤ n
C-pos⇒≤ {n} {k} pos with k ≤? n
... | yes k≤n = k≤n
... | no k≰n = ⊥-elim (<⇒≢ pos (sym (C-empty (≰⇒> k≰n))))

ones : List Bool → ℕ
ones [] = 0
ones (true ∷ w) = suc (ones w)
ones (false ∷ w) = ones w

zeros : ℕ → List Bool
zeros zero = []
zeros (suc n) = false ∷ zeros n

unrank : ℕ → ℕ → ℕ → List Bool
unrank zero k r = []
unrank (suc n) zero r = zeros (suc n)
unrank (suc n) (suc k) r with r <? C n k
... | yes _ = true ∷ unrank n k r
... | no _ = false ∷ unrank n (suc k) (r ∸ C n k)

-- Number of words skipped by a leading 0 when k ones remain.
skip : ℕ → ℕ → ℕ
skip n zero = 0
skip n (suc k) = C n k

rank : List Bool → ℕ
rank [] = 0
rank (true ∷ w) = rank w
rank (false ∷ w) = skip (length w) (ones w) + rank w

------------------------------------------------------------------------
-- Properties of unrank

length-zeros : ∀ n → length (zeros n) ≡ n
length-zeros zero = refl
length-zeros (suc n) = cong suc (length-zeros n)

ones-zeros : ∀ n → ones (zeros n) ≡ 0
ones-zeros zero = refl
ones-zeros (suc n) = ones-zeros n

rank-zeros : ∀ n → rank (zeros n) ≡ 0
rank-zeros zero = refl
rank-zeros (suc n) = trans (cong (λ o → skip (length (zeros n)) o + rank (zeros n)) (ones-zeros n)) (rank-zeros n)

length-unrank : ∀ n k r → length (unrank n k r) ≡ n
length-unrank zero k r = refl
length-unrank (suc n) zero r = length-zeros (suc n)
length-unrank (suc n) (suc k) r with r <? C n k
... | yes _ = cong suc (length-unrank n k r)
... | no _ = cong suc (length-unrank n (suc k) (r ∸ C n k))

-- In the second branch, r − C(n, k) < C(n, k + 1), so k + 1 ≤ n.
skip-bound : ∀ {n k r} → r < C (suc n) (suc k) → ¬ (r < C n k) → r ∸ C n k < C n (suc k)
skip-bound {n} {k} {r} r< r≮ = +-cancelˡ-< (C n k) (r ∸ C n k) (C n (suc k))
  (subst (_< C n k + C n (suc k)) (sym (m+[n∸m]≡n (≮⇒≥ r≮))) r<)

ones-unrank : ∀ n k r → k ≤ n → r < C n k → ones (unrank n k r) ≡ k
ones-unrank zero zero r _ _ = refl
ones-unrank (suc n) zero r _ _ = ones-zeros (suc n)
ones-unrank (suc n) (suc k) r (s≤s k≤n) r< with r <? C n k
... | yes r<′ = cong suc (ones-unrank n k r k≤n r<′)
... | no r≮ = ones-unrank n (suc k) (r ∸ C n k) (C-pos⇒≤ (≤-<-trans z≤n b)) b
  where b = skip-bound {n} {k} r< r≮

rank-unrank : ∀ n k r → k ≤ n → r < C n k → rank (unrank n k r) ≡ r
rank-unrank zero zero zero _ _ = refl
rank-unrank (suc n) zero zero _ _ = rank-zeros (suc n)
rank-unrank zero zero (suc r) _ (s≤s ())
rank-unrank (suc n) zero (suc r) _ (s≤s ())
rank-unrank (suc n) (suc k) r (s≤s k≤n) r< with r <? C n k
... | yes r<′ = rank-unrank n k r k≤n r<′
... | no r≮ = begin
    skip (length w) (ones w) + rank w
      ≡⟨ cong₂ (λ L o → skip L o + rank w) (length-unrank n (suc k) _) (ones-unrank n (suc k) _ k+1≤n b) ⟩
    C n k + rank w
      ≡⟨ cong (C n k +_) (rank-unrank n (suc k) (r ∸ C n k) k+1≤n b) ⟩
    C n k + (r ∸ C n k)
      ≡⟨ m+[n∸m]≡n (≮⇒≥ r≮) ⟩
    r  ∎
  where
  open ≡-Reasoning
  b = skip-bound {n} {k} r< r≮
  k+1≤n = C-pos⇒≤ (≤-<-trans z≤n b)
  w = unrank n (suc k) (r ∸ C n k)

------------------------------------------------------------------------
-- Properties of rank

rank< : ∀ w → rank w < C (length w) (ones w)
rank< [] = s≤s z≤n
rank< (true ∷ w) = <-≤-trans (rank< w) (m≤m+n _ _)
rank< (false ∷ w) with ones w | rank< w
... | zero | r< = subst (λ x → x < 1) (sym (+-identityˡ (rank w))) r<
... | suc o | r< = +-monoʳ-< (C (length w) o) r<

zeros-of-ones : ∀ w → ones w ≡ 0 → zeros (length w) ≡ w
zeros-of-ones [] _ = refl
zeros-of-ones (false ∷ w) e = cong (false ∷_) (zeros-of-ones w e)

unrank-rank : ∀ w → unrank (length w) (ones w) (rank w) ≡ w
unrank-rank [] = refl
unrank-rank (true ∷ w) with rank w <? C (length w) (ones w)
... | yes _ = cong (true ∷_) (unrank-rank w)
... | no r≮ = ⊥-elim (r≮ (rank< w))
unrank-rank (false ∷ w) with ones w in o | rank< w | unrank-rank w
... | zero | _ | _ = cong (false ∷_) (zeros-of-ones w o)
... | suc k | r< | ih with C (length w) k + rank w <? C (length w) k
...   | yes bad = ⊥-elim (m+n≮m _ _ bad)
...   | no _ = cong (false ∷_) (trans (cong (unrank (length w) (suc k)) (m+n∸m≡n (C (length w) k) (rank w))) ih)
