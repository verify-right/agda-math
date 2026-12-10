{-# OPTIONS --safe --without-K #-}
-- Mixed-radix numerals.
--
-- For bases b₀, b₁, …, b_{k−1}, a numeral is a digit vector (r₀, …, r_{k−1})
-- with rᵢ < bᵢ; its value is
--   r₀ + b₀ (r₁ + b₁ (r₂ + ⋯)) = Σᵢ rᵢ · b₀ ⋯ b_{i−1}      (Horner form, `value`).
-- Every number below B = b₀ ⋯ b_{k−1} has exactly one such representation:
-- `encode` and `decode` are mutually inverse between digit vectors and
-- Fin B (`decode-encode`, `encode-decode`), and `encode` computes the value
-- (`toℕ-encode`). Each step is the stdlib bijection Fin m × Fin n ≅ Fin (m·n)
-- (`combine`, `remQuot`). Bases may be 0 or 1; then B = 0 or the digit is
-- forced to 0.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/Combinatorics/Additive/DeBruijn.lean,
--   `isDirectIndexedSumset_britishSet`, `indexedSumset_britishSet_eq_univ`
--   (the "British number system" {P_i · r | r < b_i}, P_i = b₀⋯b_{i−1};
--   specialization to finitely many digits, as an explicit bijection).
-- Reference: N. G. de Bruijn, "On number systems", Nieuw Arch. Wisk. (3) 4
-- (1956), 15–17; D. E. Knuth, TAOCP Vol. 2, §4.1 (mixed-radix notation).
module Numeral.MixedRadix where

open import Data.Fin.Base using (Fin; zero; toℕ; combine; remQuot)
open import Data.Fin.Properties using (toℕ-combine; remQuot-combine; combine-remQuot)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-comm)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality

-- Product of the bases, multiplied on the right so that each step is
-- `combine : Fin (Π bs) → Fin b → Fin (Π bs * b)`.
Π : List ℕ → ℕ
Π [] = 1
Π (b ∷ bs) = Π bs * b

Digits : List ℕ → Set
Digits [] = ⊤
Digits (b ∷ bs) = Fin b × Digits bs

value : ∀ bs → Digits bs → ℕ
value [] tt = 0
value (b ∷ bs) (r , rs) = toℕ r + b * value bs rs

encode : ∀ bs → Digits bs → Fin (Π bs)
encode [] tt = zero
encode (b ∷ bs) (r , rs) = combine (encode bs rs) r

decode : ∀ bs → Fin (Π bs) → Digits bs
decode [] _ = tt
decode (b ∷ bs) i = split (remQuot b i)
  where
  split : Fin (Π bs) × Fin b → Digits (b ∷ bs)
  split (q , r) = r , decode bs q

toℕ-encode : ∀ bs ds → toℕ (encode bs ds) ≡ value bs ds
toℕ-encode [] tt = refl
toℕ-encode (b ∷ bs) (r , rs) = begin
  toℕ (combine (encode bs rs) r)       ≡⟨ toℕ-combine (encode bs rs) r ⟩
  b * toℕ (encode bs rs) + toℕ r        ≡⟨ +-comm _ (toℕ r) ⟩
  toℕ r + b * toℕ (encode bs rs)        ≡⟨ cong (λ v → toℕ r + b * v) (toℕ-encode bs rs) ⟩
  toℕ r + b * value bs rs               ∎
  where open ≡-Reasoning

decode-encode : ∀ bs ds → decode bs (encode bs ds) ≡ ds
decode-encode [] tt = refl
decode-encode (b ∷ bs) (r , rs) =
  trans (cong (λ (q , r′) → r′ , decode bs q) (remQuot-combine (encode bs rs) r))
        (cong (r ,_) (decode-encode bs rs))

encode-decode : ∀ bs i → encode bs (decode bs i) ≡ i
encode-decode [] zero = refl
encode-decode (b ∷ bs) i = trans
  (cong (λ x → combine x (proj₂ (remQuot {Π bs} b i))) (encode-decode bs (proj₁ (remQuot {Π bs} b i))))
  (combine-remQuot {Π bs} b i)
