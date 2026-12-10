{-# OPTIONS --safe --without-K #-}
-- Elementary symmetric polynomials on bit strings read off the binary
-- digits of the Hamming weight.
--
-- For x ∈ {0,1}ⁿ of weight w, the elementary symmetric polynomial
-- e_d(x) = Σ_{i₁<⋯<i_d} x_{i₁}⋯x_{i_d} counts the d-subsets of the support,
-- so e_d(x) = C(w, d) (`esymm-bits`). By Lucas' theorem for p = 2,
-- C(n, 2k) ≡ C(⌊n/2⌋, k) (mod 2) (`lucas-even`), hence
-- e_{2ʲ}(x) ≡ j-th binary digit of w (mod 2) (`esymm-digit`). So the
-- parities of e_1, e_2, e_4, … are a degree-2ʲ polynomial description of
-- the binary expansion of the weight, the basis of mod-2ᵏ symmetric
-- function lower bounds.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Combinatorics/BooleanFunction/SymmetricModPrime.lean,
--   `evalBitString_esymm` (direct port over ℕ),
--   `evalBitString_esymm_prime_pow` (specialization to p = 2, with the
--   digit lemma `choose_prime_pow_cast_eq_digit` proved here from Pascal's
--   rule instead of imported).
-- References: É. Lucas, "Théorie des fonctions numériques simplement
-- périodiques", Amer. J. Math. 1 (1878), §XXI; N. J. Fine, "Binomial
-- coefficients modulo a prime", Amer. Math. Monthly 54 (1947), 589–592.
module Boolean.SymmetricWeight where

open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; ⌊_/2⌋)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1])
open import Relation.Binary.PropositionalEquality

------------------------------------------------------------------------
-- Binomial coefficients by Pascal's rule

choose : ℕ → ℕ → ℕ
choose n zero = 1
choose zero (suc k) = 0
choose (suc n) (suc k) = choose n k + choose n (suc k)

-- Agreement with the standard library's factorial-based definition.
choose-C : ∀ n k → choose n k ≡ n C k
choose-C n zero = refl
choose-C zero (suc k) = refl
choose-C (suc n) (suc k) = trans (cong₂ _+_ (choose-C n k) (choose-C n (suc k))) (nCk+nC[k+1]≡[n+1]C[k+1] n k)

------------------------------------------------------------------------
-- Elementary symmetric polynomials and Hamming weight

-- e_d(x₁, …, x_n), by the recursion e_{d+1}(x ∷ xs) = x·e_d(xs) + e_{d+1}(xs).
esymm : ℕ → List ℕ → ℕ
esymm zero xs = 1
esymm (suc d) [] = 0
esymm (suc d) (x ∷ xs) = x * esymm d xs + esymm (suc d) xs

bit : Bool → ℕ
bit false = 0
bit true = 1

weight : List Bool → ℕ
weight [] = 0
weight (false ∷ xs) = weight xs
weight (true ∷ xs) = suc (weight xs)

esymm-bits : ∀ d xs → esymm d (map bit xs) ≡ choose (weight xs) d
esymm-bits zero xs = refl
esymm-bits (suc d) [] = refl
esymm-bits (suc d) (false ∷ xs) = esymm-bits (suc d) xs
esymm-bits (suc d) (true ∷ xs) = cong₂ _+_ (trans (+-identityʳ _) (esymm-bits d xs)) (esymm-bits (suc d) xs)

------------------------------------------------------------------------
-- Parity and Lucas' theorem for p = 2

odd : ℕ → Bool
odd zero = false
odd (suc n) = not (odd n)

private
  not-xor : ∀ a b → not (a xor b) ≡ not a xor b
  not-xor false b = refl
  not-xor true false = refl
  not-xor true true = refl

  xor-self : ∀ a c → a xor (a xor c) ≡ c
  xor-self false c = refl
  xor-self true c with c
  ... | false = refl
  ... | true = refl

odd-+ : ∀ m n → odd (m + n) ≡ odd m xor odd n
odd-+ zero n = refl
odd-+ (suc m) n = trans (cong not (odd-+ m n)) (not-xor (odd m) (odd n))

-- Two steps of Pascal's rule: the middle term occurs twice.
odd-pascal² : ∀ n j → odd (choose (suc (suc n)) (suc (suc j))) ≡ odd (choose n j) xor odd (choose n (suc (suc j)))
odd-pascal² n j = begin
  odd ((a + b) + (b + c))               ≡⟨ odd-+ (a + b) (b + c) ⟩
  odd (a + b) xor odd (b + c)           ≡⟨ cong₂ _xor_ (odd-+ a b) (odd-+ b c) ⟩
  (odd a xor odd b) xor (odd b xor odd c) ≡⟨ shuffle (odd a) (odd b) (odd c) ⟩
  odd a xor odd c                       ∎
  where
  open ≡-Reasoning
  a = choose n j
  b = choose n (suc j)
  c = choose n (suc (suc j))
  shuffle : ∀ x y z → (x xor y) xor (y xor z) ≡ x xor z
  shuffle false y z = xor-self y z
  shuffle true y z = trans (cong (_xor (y xor z)) (sym (not-xor false y))) (lemma y z)
    where
    lemma : ∀ y z → not y xor (y xor z) ≡ not z
    lemma false z = refl
    lemma true z = refl

lucas-even : ∀ n k → odd (choose n (k + k)) ≡ odd (choose ⌊ n /2⌋ k)
lucas-even n zero = refl
lucas-even zero (suc k) = refl
lucas-even (suc zero) (suc k) rewrite +-suc k k = refl
lucas-even (suc (suc n)) (suc k) rewrite +-suc k k = begin
  odd (choose (suc (suc n)) (suc (suc (k + k))))          ≡⟨ odd-pascal² n (k + k) ⟩
  odd (choose n (k + k)) xor odd (choose n (suc (suc (k + k)))) ≡⟨ cong₂ _xor_ (lucas-even n k) (step k) ⟩
  odd (choose h k) xor odd (choose h (suc k))              ≡⟨ odd-+ (choose h k) (choose h (suc k)) ⟨
  odd (choose (suc h) (suc k))                              ∎
  where
  open ≡-Reasoning
  h = ⌊ n /2⌋
  step : ∀ k → odd (choose n (suc (suc (k + k)))) ≡ odd (choose h (suc k))
  step k = trans (cong (λ i → odd (choose n i)) (cong suc (sym (+-suc k k)))) (lucas-even n (suc k))

------------------------------------------------------------------------
-- Binary digits of the weight

shift : ℕ → ℕ → ℕ
shift zero w = w
shift (suc j) w = shift j ⌊ w /2⌋

-- The j-th binary digit of w (true for 1).
digit : ℕ → ℕ → Bool
digit j w = odd (shift j w)

choose-digit : ∀ j n → odd (choose n (2 ^ j)) ≡ digit j n
choose-digit zero n = cong odd (choose-one n)
  where
  choose-one : ∀ n → choose n 1 ≡ n
  choose-one zero = refl
  choose-one (suc n) = cong suc (choose-one n)
choose-digit (suc j) n = trans (cong (λ i → odd (choose n i)) (cong (2 ^ j +_) (+-identityʳ (2 ^ j))))
  (trans (lucas-even n (2 ^ j)) (choose-digit j ⌊ n /2⌋))

esymm-digit : ∀ j xs → odd (esymm (2 ^ j) (map bit xs)) ≡ digit j (weight xs)
esymm-digit j xs = trans (cong odd (esymm-bits (2 ^ j) xs)) (choose-digit j (weight xs))
