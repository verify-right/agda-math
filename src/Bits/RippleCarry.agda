------------------------------------------------------------------------
-- Ripple-carry addition of fixed-width bit vectors
--
-- A w-bit word is a little-endian vector of bits with value
-- ⟦b₀ … b_{w−1}⟧ = Σ bᵢ 2ⁱ < 2ʷ (`value-bound`).  The ripple-carry adder
-- computes, from words a, b and a carry-in c, a sum word s and a
-- carry-out c′ with
--
--   ⟦s⟧ + 2ʷ · c′ = ⟦a⟧ + ⟦b⟧ + c                         (`add-correct`).
--
-- Hence s is the w-bit wrap-around sum, and c′ is the unsigned overflow
-- flag: c′ = 1 exactly when ⟦a⟧ + ⟦b⟧ + c ≥ 2ʷ (`overflow-sound`,
-- `no-overflow`).  This relates the executable bit-level operation to
-- natural-number addition, the first step in refining ℕ arithmetic to
-- machine words.
--
-- Reference: D. E. Knuth, "The Art of Computer Programming", Vol. 2,
-- 3rd ed., §4.3.1, Algorithm A (addition of nonnegative integers in
-- radix b, here b = 2).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Bits.RippleCarry where

open import Data.Bool.Base using (Bool; true; false; _xor_; _∧_; _∨_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

bit : Bool → ℕ
bit false = 0
bit true  = 1

value : ∀ {w} → Vec Bool w → ℕ
value []       = 0
value (b ∷ bs) = bit b + 2 * value bs

bit≤1 : ∀ b → bit b ≤ 1
bit≤1 false = z≤n
bit≤1 true  = s≤s z≤n

value-bound : ∀ {w} (bs : Vec Bool w) → value bs < 2 ^ w
value-bound []       = s≤s z≤n
value-bound {suc w} (b ∷ bs) = begin-strict
  bit b + 2 * value bs        ≤⟨ ℕP.+-monoˡ-≤ _ (bit≤1 b) ⟩
  1 + 2 * value bs            <⟨ ℕP.n<1+n _ ⟩
  suc (1 + 2 * value bs)      ≡⟨ law (value bs) ⟩
  2 * suc (value bs)          ≤⟨ ℕP.*-monoʳ-≤ 2 (value-bound bs) ⟩
  2 * 2 ^ w                   ∎
  where
  open ℕP.≤-Reasoning
  law : ∀ v → suc (1 + 2 * v) ≡ 2 * suc v
  law = solve-∀

-- One full adder: sum and carry of three bits.
full : Bool → Bool → Bool → Bool × Bool
full a b c = (a xor b xor c) , ((a ∧ b) ∨ (c ∧ (a xor b)))

full-correct : ∀ a b c → bit (proj₁ (full a b c)) + 2 * bit (proj₂ (full a b c))
                         ≡ bit a + bit b + bit c
full-correct false false false = refl
full-correct false false true  = refl
full-correct false true  false = refl
full-correct false true  true  = refl
full-correct true  false false = refl
full-correct true  false true  = refl
full-correct true  true  false = refl
full-correct true  true  true  = refl

add : ∀ {w} → Vec Bool w → Vec Bool w → Bool → Vec Bool w × Bool
add []       []       c = [] , c
add (a ∷ as) (b ∷ bs) c =
  let (s , c₁) = full a b c
      (ss , c′) = add as bs c₁
  in s ∷ ss , c′

add-correct : ∀ {w} (as bs : Vec Bool w) c →
  value (proj₁ (add as bs c)) + 2 ^ w * bit (proj₂ (add as bs c))
    ≡ value as + value bs + bit c
add-correct []       []       c = ℕP.+-identityʳ (bit c)
add-correct {suc w} (a ∷ as) (b ∷ bs) c = begin
  (s + 2 * value ss) + 2 * 2 ^ w * bit c′
    ≡⟨ law₁ s (value ss) (2 ^ w) (bit c′) ⟩
  s + 2 * (value ss + 2 ^ w * bit c′)
    ≡⟨ cong (λ t → s + 2 * t) (add-correct as bs c₁) ⟩
  s + 2 * (value as + value bs + bit c₁)
    ≡⟨ law₂ s (value as) (value bs) (bit c₁) ⟩
  (s + 2 * bit c₁) + 2 * value as + 2 * value bs
    ≡⟨ cong (λ t → t + 2 * value as + 2 * value bs) (full-correct a b c) ⟩
  bit a + bit b + bit c + 2 * value as + 2 * value bs
    ≡⟨ law₃ (bit a) (bit b) (bit c) (value as) (value bs) ⟩
  (bit a + 2 * value as) + (bit b + 2 * value bs) + bit c ∎
  where
  open ≡-Reasoning
  s  = bit (proj₁ (full a b c))
  c₁ = proj₂ (full a b c)
  ss = proj₁ (add as bs c₁)
  c′ = proj₂ (add as bs c₁)
  law₁ : ∀ s v p k → (s + 2 * v) + 2 * p * k ≡ s + 2 * (v + p * k)
  law₁ = solve-∀
  law₂ : ∀ s x y c → s + 2 * (x + y + c) ≡ (s + 2 * c) + 2 * x + 2 * y
  law₂ = solve-∀
  law₃ : ∀ a b c x y → a + b + c + 2 * x + 2 * y ≡ (a + 2 * x) + (b + 2 * y) + c
  law₃ = solve-∀

-- The carry-out is the overflow flag.
overflow-sound : ∀ {w} (as bs : Vec Bool w) c → proj₂ (add as bs c) ≡ true →
                 2 ^ w ≤ value as + value bs + bit c
overflow-sound {w} as bs c eq = begin
  2 ^ w                                              ≡⟨ sym (ℕP.*-identityʳ (2 ^ w)) ⟩
  2 ^ w * 1                                          ≡⟨ cong (λ b → 2 ^ w * bit b) (sym eq) ⟩
  2 ^ w * bit (proj₂ (add as bs c))                  ≤⟨ ℕP.m≤n+m _ _ ⟩
  value (proj₁ (add as bs c)) + 2 ^ w * bit (proj₂ (add as bs c)) ≡⟨ add-correct as bs c ⟩
  value as + value bs + bit c ∎
  where open ℕP.≤-Reasoning

no-overflow : ∀ {w} (as bs : Vec Bool w) c → proj₂ (add as bs c) ≡ false →
              value (proj₁ (add as bs c)) ≡ value as + value bs + bit c
no-overflow {w} as bs c eq = trans
  (sym (trans (cong (λ b → value (proj₁ (add as bs c)) + 2 ^ w * bit b) eq)
              (trans (cong (value (proj₁ (add as bs c)) +_) (ℕP.*-zeroʳ (2 ^ w)))
                     (ℕP.+-identityʳ _))))
  (add-correct as bs c)
