{-# OPTIONS --safe --without-K #-}
-- Addition chains.
--
-- An addition chain 1 = a₀ < a₁ < ⋯ < a_k (strictness aside) has each aᵢ
-- the sum of two earlier (possibly equal) entries. Here a chain is built
-- step by step, each step naming two earlier positions, so every value of
-- `Chain k` is a valid chain with k additions. Values are stored newest
-- first. Results:
--   * every entry of a k-step chain is at most 2ᵏ (`bound`), so reaching n
--     takes at least log₂ n steps (`target-bound`);
--   * in every monoid, running the chain on x computes x^aᵢ at every
--     position (`eval-correct`): a chain is an exponentiation program;
--   * the left-to-right binary method (square-and-multiply) is a chain:
--     for a bit string b, `binary b` reaches 1b₁⋯b_m (binary) in
--     m + (number of ones) ≤ 2m steps (`binary-target`, `binary-length`),
--     and 2^m ≤ 1b₁⋯b_m (`horner-≥`), so the optimum lies in [m, 2m].
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/NumberTheory/Additive/AdditionChain/Basic.lean,
--   `IsAdditionChain`, `AdditionChain.le_two_pow`,
--   `le_two_pow_minAddChainLength`;
--   PaperLib/NumberTheory/Additive/AdditionChain/BrauerScheme.lean,
--   `KBrauerScheme` (the binary method is the case k = 2)
--   (constructive counterpart: chains as an inductive type; minimal length
--   is not defined, the bounds are stated for each chain).
-- Reference: D. E. Knuth, The Art of Computer Programming, Vol. 2, 3rd
-- ed., §4.6.3; A. Brauer, "On addition chains", Bull. Amer. Math. Soc. 45
-- (1939), 736–739.
module AdditionChain.Base where

open import Algebra.Bundles using (Monoid)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc; fromℕ)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality

infixl 5 _⊕[_,_]

data Chain : ℕ → Set where
  one : Chain 0
  _⊕[_,_] : ∀ {k} → Chain k → Fin (suc k) → Fin (suc k) → Chain (suc k)

values : ∀ {k} → Chain k → Vec ℕ (suc k)
values one = 1 ∷ []
values (c ⊕[ i , j ]) = (lookup (values c) i + lookup (values c) j) ∷ values c

target : ∀ {k} → Chain k → ℕ
target c = lookup (values c) zero

------------------------------------------------------------------------
-- Upper bound

bound : ∀ {k} (c : Chain k) i → lookup (values c) i ≤ 2 ^ k
bound one zero = ≤-refl
bound {suc k} (c ⊕[ i , j ]) zero = begin
  lookup (values c) i + lookup (values c) j   ≤⟨ +-mono-≤ (bound c i) (bound c j) ⟩
  2 ^ k + 2 ^ k                               ≡⟨ cong (2 ^ k +_) (sym (+-identityʳ (2 ^ k))) ⟩
  2 ^ suc k                                   ∎
  where open ≤-Reasoning
bound {suc k} (c ⊕[ i , j ]) (suc l) = ≤-trans (bound c l) (m≤m+n (2 ^ k) (2 ^ k + 0))

target-bound : ∀ {k} (c : Chain k) → target c ≤ 2 ^ k
target-bound c = bound c zero

-- The oldest entry is 1.
oldest : ∀ {k} (c : Chain k) → lookup (values c) (fromℕ k) ≡ 1
oldest one = refl
oldest (c ⊕[ i , j ]) = oldest c

------------------------------------------------------------------------
-- The binary method

bit : Bool → ℕ
bit false = 0
bit true = 1

-- Value of the bit string b₁…b_m read after a leading value v.
horner : ℕ → List Bool → ℕ
horner v [] = v
horner v (b ∷ bs) = horner (2 * v + bit b) bs

-- Double the target, then add the initial 1 if the bit is set.
step : ∀ {k} → Chain k → (b : Bool) → Chain (suc (bit b) + k)
step c false = c ⊕[ zero , zero ]
step {k} c true = c ⊕[ zero , zero ] ⊕[ zero , fromℕ (suc k) ]

target-step : ∀ {k} (c : Chain k) b → target (step c b) ≡ 2 * target c + bit b
target-step c false = double (target c)
  where
  double : ∀ t → t + t ≡ 2 * t + 0
  double t = trans (cong (t +_) (sym (+-identityʳ t))) (sym (+-identityʳ _))
target-step c true = cong₂ _+_ (cong (target c +_) (sym (+-identityʳ (target c)))) (oldest (c ⊕[ zero , zero ]))

binary′ : ∀ {k} → Chain k → List Bool → Σ ℕ Chain
binary′ c [] = _ , c
binary′ c (b ∷ bs) = binary′ (step c b) bs

binary : List Bool → Σ ℕ Chain
binary = binary′ one

ones : List Bool → ℕ
ones [] = 0
ones (b ∷ bs) = bit b + ones bs

binary′-target : ∀ {k} (c : Chain k) bs → target (proj₂ (binary′ c bs)) ≡ horner (target c) bs
binary′-target c [] = refl
binary′-target c (b ∷ bs) = trans (binary′-target (step c b) bs) (cong (λ v → horner v bs) (target-step c b))

binary′-length : ∀ {k} (c : Chain k) bs → proj₁ (binary′ c bs) ≡ length bs + ones bs + k
binary′-length {k} c [] = refl
binary′-length {k} c (b ∷ bs) = trans (binary′-length (step c b) bs) (arith (length bs) (ones bs) (bit b) k)
  where
  open import Data.Nat.Tactic.RingSolver using (solve-∀)
  arith : ∀ l o t k → l + o + (suc t + k) ≡ suc l + (t + o) + k
  arith = solve-∀

binary-target : ∀ bs → target (proj₂ (binary bs)) ≡ horner 1 bs
binary-target = binary′-target one

binary-length : ∀ bs → proj₁ (binary bs) ≤ 2 * length bs
binary-length bs = begin
  proj₁ (binary bs)            ≡⟨ binary′-length one bs ⟩
  length bs + ones bs + 0      ≡⟨ +-identityʳ _ ⟩
  length bs + ones bs          ≤⟨ +-monoʳ-≤ (length bs) (ones-≤ bs) ⟩
  length bs + length bs        ≡⟨ cong (length bs +_) (sym (+-identityʳ (length bs))) ⟩
  2 * length bs                ∎
  where
  open ≤-Reasoning
  ones-≤ : ∀ bs → ones bs ≤ length bs
  ones-≤ [] = z≤n
  ones-≤ (false ∷ bs) = m≤n⇒m≤1+n (ones-≤ bs)
  ones-≤ (true ∷ bs) = s≤s (ones-≤ bs)

-- 1b₁⋯b_m ≥ 2^m.
horner-≥ : ∀ v bs → v * 2 ^ length bs ≤ horner v bs
horner-≥ v [] = ≤-reflexive (*-identityʳ v)
horner-≥ v (b ∷ bs) = begin
  v * (2 * 2 ^ length bs)         ≡⟨ sym (*-assoc v 2 _) ⟩
  v * 2 * 2 ^ length bs           ≡⟨ cong (_* 2 ^ length bs) (*-comm v 2) ⟩
  2 * v * 2 ^ length bs           ≤⟨ *-monoˡ-≤ (2 ^ length bs) (m≤m+n (2 * v) (bit b)) ⟩
  (2 * v + bit b) * 2 ^ length bs ≤⟨ horner-≥ (2 * v + bit b) bs ⟩
  horner (2 * v + bit b) bs       ∎
  where open ≤-Reasoning

------------------------------------------------------------------------
-- Semantics in a monoid

module Exponentiation {m ℓ} (M : Monoid m ℓ) where
  open Monoid M using (Carrier; _≈_; _∙_; ε; identityˡ; identityʳ; assoc; ∙-cong; ∙-congˡ)
    renaming (sym to ≈-sym; trans to ≈-trans)

  _^ᴹ_ : Carrier → ℕ → Carrier
  x ^ᴹ zero = ε
  x ^ᴹ suc n = x ∙ x ^ᴹ n

  ^ᴹ-+ : ∀ x p q → x ^ᴹ (p + q) ≈ x ^ᴹ p ∙ x ^ᴹ q
  ^ᴹ-+ x zero q = ≈-sym (identityˡ _)
  ^ᴹ-+ x (suc p) q = ≈-trans (∙-congˡ (^ᴹ-+ x p q)) (≈-sym (assoc _ _ _))

  -- Run the chain on x: one multiplication per step.
  eval : ∀ {k} → Chain k → Carrier → Vec Carrier (suc k)
  eval one x = x ∷ []
  eval (c ⊕[ i , j ]) x = (lookup (eval c x) i ∙ lookup (eval c x) j) ∷ eval c x

  eval-correct : ∀ {k} (c : Chain k) x l → lookup (eval c x) l ≈ x ^ᴹ lookup (values c) l
  eval-correct one x zero = ≈-sym (identityʳ x)
  eval-correct (c ⊕[ i , j ]) x zero = ≈-trans (∙-cong (eval-correct c x i) (eval-correct c x j)) (≈-sym (^ᴹ-+ x (lookup (values c) i) (lookup (values c) j)))
  eval-correct (c ⊕[ i , j ]) x (suc l) = eval-correct c x l
