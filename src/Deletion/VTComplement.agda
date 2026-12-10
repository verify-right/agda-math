{-# OPTIONS --safe --without-K #-}
-- Complementing a word reflects its Varshamov–Tenengolts syndrome.
--
-- For x ∈ {0,1}ᵏ and its complement x̄ (every bit flipped),
--   Σ i·x̄ᵢ + Σ i·xᵢ = 1 + 2 + ⋯ + k = k(k+1)/2         (`complement-weight`),
-- so complementation maps VT_a(k) onto VT_{k(k+1)/2 − a}(k): the syndrome
-- of x̄ is determined by that of x (`complement-syndrome`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/VarshamovTenengoltsEdit.lean,
--   `CodingTheory.flipWord`, `vtSyndrome_flipWord`,
--   `flipWord_mem_vtCodeMod_iff` (direct port for lists; the residue
--   statement is given for general modulus M).
-- Reference: N. J. A. Sloane, "On single-deletion-correcting codes" (2002),
-- arXiv:math/0207197, §2.
module Deletion.VTComplement where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (%-distribˡ-+)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Deletion.VarshamovTenengolts using (Word; bit; weightFrom; weight)

-- i + (i + 1) + ⋯ + (i + n − 1).
run : ℕ → ℕ → ℕ
run i zero = 0
run i (suc n) = i + run (suc i) n

complement : Word → Word
complement = map not

bit-not : ∀ b → bit (not b) + bit b ≡ 1
bit-not true = refl
bit-not false = refl

complement-weightFrom : ∀ i y → weightFrom i (complement y) + weightFrom i y ≡ run i (length y)
complement-weightFrom i [] = refl
complement-weightFrom i (b ∷ y) = begin
  (bit (not b) * i + weightFrom (suc i) (complement y)) + (bit b * i + weightFrom (suc i) y)
    ≡⟨ arith (bit (not b)) (bit b) i _ _ ⟩
  (bit (not b) + bit b) * i + (weightFrom (suc i) (complement y) + weightFrom (suc i) y)
    ≡⟨ cong₂ (λ s t → s * i + t) (bit-not b) (complement-weightFrom (suc i) y) ⟩
  1 * i + run (suc i) (length y)
    ≡⟨ cong (_+ run (suc i) (length y)) (*-identityˡ i) ⟩
  run i (length (b ∷ y))  ∎
  where
  open ≡-Reasoning
  arith : ∀ p q i u v → (p * i + u) + (q * i + v) ≡ (p + q) * i + (u + v)
  arith = solve-∀

-- 2 · run i n + n = n (2i + n); in particular 2 · run 1 k = k (k + 1).
run-closed : ∀ i n → 2 * run i n + n ≡ n * (2 * i + n)
run-closed i zero = refl
run-closed i (suc n) = begin
  2 * (i + run (suc i) n) + suc n          ≡⟨ arith₁ i (run (suc i) n) n ⟩
  2 * i + suc (2 * run (suc i) n + n)       ≡⟨ cong (λ t → 2 * i + suc t) (run-closed (suc i) n) ⟩
  2 * i + suc (n * (2 * suc i + n))         ≡⟨ arith₂ i n ⟩
  suc n * (2 * i + suc n)                   ∎
  where
  open ≡-Reasoning
  arith₁ : ∀ i r n → 2 * (i + r) + suc n ≡ 2 * i + suc (2 * r + n)
  arith₁ = solve-∀
  arith₂ : ∀ i n → 2 * i + suc (n * (2 * suc i + n)) ≡ suc n * (2 * i + suc n)
  arith₂ = solve-∀

complement-weight : ∀ x → 2 * (weight (complement x) + weight x) ≡ length x * suc (length x)
complement-weight x = +-cancelʳ-≡ k _ _ (begin
  2 * (weight (complement x) + weight x) + k   ≡⟨ cong (λ t → 2 * t + k) (complement-weightFrom 1 x) ⟩
  2 * run 1 k + k                              ≡⟨ run-closed 1 k ⟩
  k * (2 + k)                                  ≡⟨ arith k ⟩
  k * suc k + k                                ∎)
  where
  open ≡-Reasoning
  k = length x
  arith : ∀ k → k * (2 + k) ≡ k * suc k + k
  arith = solve-∀

-- The syndrome of the complement mod M is determined by the syndrome of x.
complement-syndrome : ∀ M .{{_ : NonZero M}} x →
  (weight (complement x) % M + weight x % M) % M ≡ run 1 (length x) % M
complement-syndrome M x = trans (sym (%-distribˡ-+ (weight (complement x)) (weight x) M))
                                (cong (_% M) (complement-weightFrom 1 x))
