{-# OPTIONS --safe --without-K #-}
-- Words by exchange profile.
--
-- Compare a word y with a fixed word c of length n. Let lost c y count the
-- positions where c has 1 and y has 0, and gained c y the positions where
-- c has 0 and y has 1, so dist c y = lost c y + gained c y (`dist-split`).
-- If c has S ones and Z zeros, choosing y means choosing which i ones to
-- clear and which j zeros to set, independently:
--   #{y : lost c y = i, gained c y = j} = C(S, i) · C(Z, j)    (`profile-count`).
-- In particular the words of weight S at distance 2i from c number
-- C(S, i) · C(n − S, i), the summand of the constant-weight ball size.
-- Reference: MacWilliams–Sloane, Ch. 17 §2 (constant-weight codes);
-- the count is the standard product of binomial choices.
module Codes.ExchangeProfile where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; _xor_)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
open import Combinatorics.SubsetRank using (C)
open import Codes.Plotkin using (Word; ind; dist; Σ; Σ-cong; Σ-+; Σ-zero)
open import Codes.HammingBound using (words; Σ-words)

lost gained : ∀ {n} → Word n → Word n → ℕ
lost [] [] = 0
lost (a ∷ c) (b ∷ y) = ind (a ∧ not b) + lost c y
gained [] [] = 0
gained (a ∷ c) (b ∷ y) = ind (not a ∧ b) + gained c y

ones zeros : ∀ {n} → Word n → ℕ
ones [] = 0
ones (a ∷ c) = ind a + ones c
zeros [] = 0
zeros (a ∷ c) = ind (not a) + zeros c

ones+zeros : ∀ {n} (c : Word n) → ones c + zeros c ≡ n
ones+zeros [] = refl
ones+zeros (true ∷ c) = cong suc (ones+zeros c)
ones+zeros (false ∷ c) = trans (+-suc (ones c) (zeros c)) (cong suc (ones+zeros c))

dist-split : ∀ {n} (c y : Word n) → dist c y ≡ lost c y + gained c y
dist-split [] [] = refl
dist-split (true ∷ c) (true ∷ y) = dist-split c y
dist-split (true ∷ c) (false ∷ y) = cong suc (dist-split c y)
dist-split (false ∷ c) (true ∷ y) = trans (cong suc (dist-split c y)) (sym (+-suc (lost c y) _))
dist-split (false ∷ c) (false ∷ y) = dist-split c y

-- Weight bookkeeping: ones y + lost c y = ones c + gained c y.
ones-exchange : ∀ {n} (c y : Word n) → ones y + lost c y ≡ ones c + gained c y
ones-exchange [] [] = refl
ones-exchange (true ∷ c) (true ∷ y) = cong suc (ones-exchange c y)
ones-exchange (true ∷ c) (false ∷ y) = trans (+-suc (ones y) _) (cong suc (ones-exchange c y))
ones-exchange (false ∷ c) (true ∷ y) = trans (cong suc (ones-exchange c y)) (sym (+-suc (ones c) _))
ones-exchange (false ∷ c) (false ∷ y) = ones-exchange c y

-- 1 if a = b, else 0.
eq : ℕ → ℕ → ℕ
eq zero zero = 1
eq zero (suc b) = 0
eq (suc a) zero = 0
eq (suc a) (suc b) = eq a b

profile : ∀ {n} → Word n → ℕ → ℕ → ℕ
profile {n} c i j = Σ (words n) (λ y → eq (lost c y) i * eq (gained c y) j)

private
  killed : ∀ {n} (f : Word n → ℕ) → Σ (words n) (λ y → f y * 0) ≡ 0
  killed {n} f = trans (Σ-cong (words n) (λ y → *-zeroʳ (f y))) (Σ-zero (words n))

profile-count : ∀ {n} (c : Word n) i j → profile c i j ≡ C (ones c) i * C (zeros c) j
profile-count [] zero zero = refl
profile-count [] zero (suc j) = refl
profile-count [] (suc i) zero = refl
profile-count [] (suc i) (suc j) = refl
profile-count {suc n} (true ∷ c) i j =
  trans (Σ-words n (λ y → eq (lost (true ∷ c) y) i * eq (gained (true ∷ c) y) j)) (go i)
  where
  go : ∀ i → Σ (words n) (λ y → eq (suc (lost c y)) i * eq (gained c y) j)
           + Σ (words n) (λ y → eq (lost c y) i * eq (gained c y) j)
           ≡ C (suc (ones c)) i * C (zeros c) j
  go zero = trans (cong (_+ profile c zero j) (Σ-zero (words n))) (profile-count c zero j)
  go (suc i) = begin
    profile c i j + profile c (suc i) j
      ≡⟨ cong₂ _+_ (profile-count c i j) (profile-count c (suc i) j) ⟩
    C (ones c) i * C (zeros c) j + C (ones c) (suc i) * C (zeros c) j
      ≡⟨ sym (*-distribʳ-+ (C (zeros c) j) (C (ones c) i) _) ⟩
    C (suc (ones c)) (suc i) * C (zeros c) j ∎
    where open ≡-Reasoning
profile-count {suc n} (false ∷ c) i j =
  trans (Σ-words n (λ y → eq (lost (false ∷ c) y) i * eq (gained (false ∷ c) y) j)) (go j)
  where
  go : ∀ j → Σ (words n) (λ y → eq (lost c y) i * eq (gained c y) j)
           + Σ (words n) (λ y → eq (lost c y) i * eq (suc (gained c y)) j)
           ≡ C (ones c) i * C (suc (zeros c)) j
  go zero = trans (cong₂ _+_ (profile-count c i zero) (killed (λ y → eq (lost c y) i)))
                  (+-identityʳ _)
  go (suc j) = begin
    profile c i (suc j) + profile c i j
      ≡⟨ cong₂ _+_ (profile-count c i (suc j)) (profile-count c i j) ⟩
    C (ones c) i * C (zeros c) (suc j) + C (ones c) i * C (zeros c) j
      ≡⟨ +-comm (C (ones c) i * C (zeros c) (suc j)) _ ⟩
    C (ones c) i * C (zeros c) j + C (ones c) i * C (zeros c) (suc j)
      ≡⟨ sym (*-distribˡ-+ (C (ones c) i) (C (zeros c) j) _) ⟩
    C (ones c) i * C (suc (zeros c)) (suc j) ∎
    where open ≡-Reasoning
