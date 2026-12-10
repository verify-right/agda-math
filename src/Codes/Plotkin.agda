{-# OPTIONS --safe --without-K #-}
-- The Plotkin bound for binary codes.
--
-- Let C be a list of M binary words of length n whose distinct entries
-- (distinct list positions) have Hamming distance at least d. Summing the
-- distance over all ordered pairs P = Σₓ Σᵧ d(x, y):
--   * P ≥ M (M − 1) d, from the pairwise hypothesis (`pairs-lower`);
--   * 2P ≤ n M², since a coordinate with o ones and z zeros contributes
--     2oz and 4oz ≤ (o + z)² (`pairs-upper`).
-- Hence 2 d M (M − 1) ≤ n M² (`plotkin`) and, when 2d > n,
-- M (2d − n) ≤ 2d (`plotkin-size`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/PlotkinGriesmer.lean,
--   `TauCeti.card_mul_sum_hammingDist_le`, `TauCeti.plotkin_mul_le`
--   (specialized to the binary alphabet; codes are lists with the distance
--   condition on distinct positions, so repeated words force d = 0).
-- Reference: M. Plotkin, "Binary codes with specified minimum distance",
-- IRE Trans. Inf. Theory 6 (1960), 445–450, doi:10.1109/TIT.1960.1057584;
-- MacWilliams–Sloane, The Theory of Error-Correcting Codes, Ch. 2 §2, Theorem 1.
module Codes.Plotkin where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Nat.ListAction using (sum)
open import Data.List.Properties using (length-map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; []; _∷_; head; tail)
open import Relation.Binary.PropositionalEquality

Word : ℕ → Set
Word = Vec Bool

ind : Bool → ℕ
ind true = 1
ind false = 0

dist : ∀ {n} → Word n → Word n → ℕ
dist [] [] = 0
dist (x ∷ xs) (y ∷ ys) = ind (x xor y) + dist xs ys

private
  xor-self : ∀ b → b xor b ≡ false
  xor-self false = refl
  xor-self true = refl

  xor-comm : ∀ a b → a xor b ≡ b xor a
  xor-comm false false = refl
  xor-comm false true = refl
  xor-comm true false = refl
  xor-comm true true = refl

dist-self : ∀ {n} (x : Word n) → dist x x ≡ 0
dist-self [] = refl
dist-self (x ∷ xs) rewrite xor-self x = dist-self xs

dist-comm : ∀ {n} (x y : Word n) → dist x y ≡ dist y x
dist-comm [] [] = refl
dist-comm (x ∷ xs) (y ∷ ys) rewrite xor-comm x y | dist-comm xs ys = refl

------------------------------------------------------------------------
-- Sums over lists

Σ : ∀ {a} {A : Set a} → List A → (A → ℕ) → ℕ
Σ C f = sum (map f C)

Σ-cong : ∀ {a} {A : Set a} (C : List A) {f g : A → ℕ} → (∀ x → f x ≡ g x) → Σ C f ≡ Σ C g
Σ-cong [] e = refl
Σ-cong (x ∷ C) e = cong₂ _+_ (e x) (Σ-cong C e)

Σ-+ : ∀ {a} {A : Set a} (C : List A) (f g : A → ℕ) → Σ C (λ x → f x + g x) ≡ Σ C f + Σ C g
Σ-+ [] f g = refl
Σ-+ (x ∷ C) f g rewrite Σ-+ C f g = arith (f x) (g x) (Σ C f) (Σ C g)
  where
  arith : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  arith = solve-∀

Σ-map : ∀ {a b} {A : Set a} {B : Set b} (C : List A) (π : A → B) (f : B → ℕ) → Σ (map π C) f ≡ Σ C (λ x → f (π x))
Σ-map [] π f = refl
Σ-map (x ∷ C) π f = cong (f (π x) +_) (Σ-map C π f)

Σ-zero : ∀ {a} {A : Set a} (C : List A) → Σ C (λ _ → 0) ≡ 0
Σ-zero [] = refl
Σ-zero (x ∷ C) = Σ-zero C

Σ-≥ : ∀ {a} {A : Set a} {C : List A} {f : A → ℕ} {d} → All (λ y → d ≤ f y) C → length C * d ≤ Σ C f
Σ-≥ [] = z≤n
Σ-≥ (p ∷ ps) = +-mono-≤ p (Σ-≥ ps)

-- Sum over ordered pairs.
pairs : ∀ {n} → List (Word n) → ℕ
pairs C = Σ C (λ x → Σ C (λ y → dist x y))

------------------------------------------------------------------------
-- Lower bound

Far : ℕ → ∀ {n} → Word n → Word n → Set
Far d x y = d ≤ dist x y

pairs-cons : ∀ {n} (x : Word n) C →
  pairs (x ∷ C) ≡ (Σ C (λ y → dist x y) + Σ C (λ y → dist x y)) + pairs C
pairs-cons x C = begin
  (dist x x + Σ C (dist x)) + Σ C (λ y → dist y x + Σ C (dist y))
    ≡⟨ cong₂ (λ a b → (a + Σ C (dist x)) + b) (dist-self x) (Σ-+ C (λ y → dist y x) _) ⟩
  Σ C (dist x) + (Σ C (λ y → dist y x) + pairs C)
    ≡⟨ cong (λ t → Σ C (dist x) + (t + pairs C)) (Σ-cong C (λ y → dist-comm y x)) ⟩
  Σ C (dist x) + (Σ C (dist x) + pairs C)
    ≡⟨ sym (+-assoc (Σ C (dist x)) _ _) ⟩
  (Σ C (dist x) + Σ C (dist x)) + pairs C  ∎
  where open ≡-Reasoning

pairs-lower : ∀ {n d} {C : List (Word n)} → AllPairs (Far d) C →
  length C * pred (length C) * d ≤ pairs C
pairs-lower [] = z≤n
pairs-lower {d = d} {x ∷ C} (far ∷ rest) = begin
  suc m * pred (suc m) * d          ≡⟨ arith m d ⟩
  (m * d + m * d) + m * pred m * d  ≤⟨ +-mono-≤ (+-mono-≤ (Σ-≥ far) (Σ-≥ far)) (pairs-lower rest) ⟩
  (Σ C (dist x) + Σ C (dist x)) + pairs C ≡⟨ sym (pairs-cons x C) ⟩
  pairs (x ∷ C)  ∎
  where
  open ≤-Reasoning
  m = length C
  arith : ∀ m d → suc m * pred (suc m) * d ≡ (m * d + m * d) + m * pred m * d
  arith zero d = refl
  arith (suc k) d = solve-∀′ k d
    where
    solve-∀′ : ∀ k d → suc (suc k) * suc k * d ≡ (suc k * d + suc k * d) + suc k * k * d
    solve-∀′ = solve-∀

------------------------------------------------------------------------
-- Upper bound

ones zeros : List Bool → ℕ
ones bs = Σ bs ind
zeros bs = Σ bs (λ b → ind (true xor b))

private
  row-true : ∀ bs → Σ bs (λ c → ind (true xor c)) ≡ zeros bs
  row-true bs = refl
  row-false : ∀ bs → Σ bs (λ c → ind (false xor c)) ≡ ones bs
  row-false bs = refl

  length-split : ∀ bs → ones bs + zeros bs ≡ length bs
  length-split [] = refl
  length-split (true ∷ bs) = cong suc (length-split bs)
  length-split (false ∷ bs) = trans (+-suc (ones bs) (zeros bs)) (cong suc (length-split bs))

-- Pairs at one coordinate.
column : List Bool → ℕ
column bs = Σ bs (λ a → Σ bs (λ b → ind (a xor b)))

column-count : ∀ bs → column bs ≡ 2 * ones bs * zeros bs
column-count [] = refl
column-count (b ∷ bs) = trans (step b) (shape b)
  where
  open ≡-Reasoning
  row : Bool → ℕ
  row a = Σ bs (λ c → ind (a xor c))
  step : ∀ b → column (b ∷ bs) ≡ (row b + row b) + column bs
  step b = begin
    (ind (b xor b) + row b) + Σ bs (λ c → ind (c xor b) + row c)
      ≡⟨ cong₂ (λ u v → (ind u + row b) + v) (xor-self b) (Σ-+ bs (λ c → ind (c xor b)) row) ⟩
    row b + (Σ bs (λ c → ind (c xor b)) + column bs)
      ≡⟨ cong (λ t → row b + (t + column bs)) (Σ-cong bs (λ c → cong ind (xor-comm c b))) ⟩
    row b + (row b + column bs)
      ≡⟨ sym (+-assoc (row b) _ _) ⟩
    (row b + row b) + column bs  ∎
  shape : ∀ b → (row b + row b) + column bs ≡ 2 * ones (b ∷ bs) * zeros (b ∷ bs)
  shape true rewrite column-count bs = arith (ones bs) (zeros bs)
    where
    arith : ∀ o z → (z + z) + 2 * o * z ≡ 2 * suc o * z
    arith = solve-∀
  shape false rewrite column-count bs = arith (ones bs) (zeros bs)
    where
    arith : ∀ o z → (o + o) + 2 * o * z ≡ 2 * o * suc z
    arith = solve-∀

four-mul : ∀ o z → 4 * o * z ≤ (o + z) * (o + z)
four-mul zero z = z≤n
four-mul (suc o) zero = ≤-trans (≤-reflexive (*-zeroʳ (4 * suc o))) z≤n
four-mul (suc o) (suc z) = begin
  4 * suc o * suc z                         ≡⟨ lhs o z ⟩
  4 * o * z + (4 * (o + z) + 4)             ≤⟨ +-monoˡ-≤ _ (four-mul o z) ⟩
  (o + z) * (o + z) + (4 * (o + z) + 4)     ≡⟨ rhs o z ⟩
  (suc o + suc z) * (suc o + suc z)  ∎
  where
  open ≤-Reasoning
  lhs : ∀ o z → 4 * suc o * suc z ≡ 4 * o * z + (4 * (o + z) + 4)
  lhs = solve-∀
  rhs : ∀ o z → (o + z) * (o + z) + (4 * (o + z) + 4) ≡ (suc o + suc z) * (suc o + suc z)
  rhs = solve-∀

column-bound : ∀ bs → 2 * column bs ≤ length bs * length bs
column-bound bs = begin
  2 * column bs                    ≡⟨ cong (2 *_) (column-count bs) ⟩
  2 * (2 * ones bs * zeros bs)     ≡⟨ arith (ones bs) (zeros bs) ⟩
  4 * ones bs * zeros bs           ≤⟨ four-mul (ones bs) (zeros bs) ⟩
  (ones bs + zeros bs) * (ones bs + zeros bs)  ≡⟨ cong (λ t → t * t) (length-split bs) ⟩
  length bs * length bs  ∎
  where
  open ≤-Reasoning
  arith : ∀ o z → 2 * (2 * o * z) ≡ 4 * o * z
  arith = solve-∀

private
  dist-cons : ∀ {n} (x y : Word (suc n)) → dist x y ≡ ind (head x xor head y) + dist (tail x) (tail y)
  dist-cons (a ∷ as) (b ∷ bs) = refl

  dist-nil : ∀ (x y : Word 0) → dist x y ≡ 0
  dist-nil [] [] = refl

pairs-split : ∀ {n} (C : List (Word (suc n))) → pairs C ≡ column (map head C) + pairs (map tail C)
pairs-split C = begin
  Σ C (λ x → Σ C (λ y → dist x y))
    ≡⟨ Σ-cong C (λ x → trans (Σ-cong C (dist-cons x)) (Σ-+ C (λ y → ind (head x xor head y)) (λ y → dist (tail x) (tail y)))) ⟩
  Σ C (λ x → Σ C (λ y → ind (head x xor head y)) + Σ C (λ y → dist (tail x) (tail y)))
    ≡⟨ Σ-+ C _ _ ⟩
  Σ C (λ x → Σ C (λ y → ind (head x xor head y))) + Σ C (λ x → Σ C (λ y → dist (tail x) (tail y)))
    ≡⟨ sym (cong₂ _+_ (trans (Σ-map C head _) (Σ-cong C (λ x → Σ-map C head _)))
                      (trans (Σ-map C tail _) (Σ-cong C (λ x → Σ-map C tail _)))) ⟩
  column (map head C) + pairs (map tail C)  ∎
  where open ≡-Reasoning

pairs-upper : ∀ {n} (C : List (Word n)) → 2 * pairs C ≤ n * (length C * length C)
pairs-upper {zero} C = ≤-reflexive (cong (2 *_) (trans (Σ-cong C (λ x → trans (Σ-cong C (dist-nil x)) (Σ-zero C))) (Σ-zero C)))
pairs-upper {suc n} C = begin
  2 * pairs C                                                   ≡⟨ cong (2 *_) (pairs-split C) ⟩
  2 * (column (map head C) + pairs (map tail C))                ≡⟨ *-distribˡ-+ 2 (column (map head C)) _ ⟩
  2 * column (map head C) + 2 * pairs (map tail C)              ≤⟨ +-mono-≤ (column-bound (map head C)) (pairs-upper (map tail C)) ⟩
  L (map head C) * L (map head C) + n * (L (map tail C) * L (map tail C))
    ≡⟨ cong₂ (λ a b → a * a + n * (b * b)) (length-map head C) (length-map tail C) ⟩
  L C * L C + n * (L C * L C)                                   ≡⟨ refl ⟩
  suc n * (L C * L C)  ∎
  where
  open ≤-Reasoning
  L : ∀ {a} {A : Set a} → List A → ℕ
  L = length

------------------------------------------------------------------------
-- The bound

plotkin : ∀ {n d} {C : List (Word n)} → AllPairs (Far d) C →
  2 * (length C * pred (length C) * d) ≤ n * (length C * length C)
plotkin {C = C} far = ≤-trans (*-monoʳ-≤ 2 (pairs-lower far)) (pairs-upper C)

-- With M ≥ 1 words and 2d > n: M (2d − n) ≤ 2d.
plotkin-size : ∀ {n d} {C : List (Word n)} → AllPairs (Far d) C →
  length C * (2 * d ∸ n) ≤ 2 * d
plotkin-size {n} {d} {[]} far = z≤n
plotkin-size {n} {d} {x ∷ C} far = begin
  M * (2 * d ∸ n)        ≡⟨ *-distribˡ-∸ M (2 * d) n ⟩
  M * (2 * d) ∸ M * n    ≤⟨ m≤n+o⇒m∸n≤o (M * (2 * d)) (M * n) key ⟩
  2 * d  ∎
  where
  open ≤-Reasoning
  m = length C
  M = suc m
  -- 2dM(M−1) ≤ nM², cancelled by M.
  cancelled : 2 * (m * d) ≤ n * M
  cancelled = *-cancelˡ-≤ M (begin
    M * (2 * (m * d))     ≡⟨ arith₁ m d ⟩
    2 * (M * m * d)       ≤⟨ plotkin far ⟩
    n * (M * M)           ≡⟨ arith₂ n M ⟩
    M * (n * M)  ∎)
    where
    arith₁ : ∀ m d → suc m * (2 * (m * d)) ≡ 2 * (suc m * m * d)
    arith₁ = solve-∀
    arith₂ : ∀ n M → n * (M * M) ≡ M * (n * M)
    arith₂ = solve-∀
  key : M * (2 * d) ≤ M * n + 2 * d
  key = begin
    M * (2 * d)            ≡⟨ arith m d ⟩
    2 * (m * d) + 2 * d    ≤⟨ +-monoˡ-≤ (2 * d) cancelled ⟩
    n * M + 2 * d          ≡⟨ cong (_+ 2 * d) (*-comm n M) ⟩
    M * n + 2 * d  ∎
    where
    arith : ∀ m d → suc m * (2 * d) ≡ 2 * (m * d) + 2 * d
    arith = solve-∀
