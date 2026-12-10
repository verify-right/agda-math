{-# OPTIONS --safe --without-K #-}
-- The Calkin–Wilf tree: binary strings ↔ coprime pairs of positive integers.
--
-- The root is (1, 1); the node (a, b) has children (a, a + b) and
-- (a + b, b). Reading a bit string as a path (last step first) gives a
-- pair `node ds`. Results:
--   * every node is a pair of positive coprime integers (`node-positive`,
--     `node-coprime`);
--   * distinct paths give distinct pairs (`node-injective`);
--   * every pair of positive coprime integers is a node, with the path
--     computed by the subtractive Euclidean algorithm (`path`, `node-path`).
-- So a/b ↦ path is a bijection from positive rationals in lowest terms to
-- finite bit strings.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/NumberTheory/ContinuedFractions/SternDiatomic/CoprimePairs.lean,
--   `existsUnique_fusc_coprime_pair` (each coprime pair (x, y) is
--   (fusc n, fusc (n + 1)) for exactly one n);
--   PaperLib/NumberTheory/ContinuedFractions/SternDiatomic/CalkinWilf.lean,
--   `calkinWilfLeft`, `calkinWilfRight` (related result: the tree on pairs
--   instead of Stern's sequence; `Rational.SternDiatomic.node-fusc`
--   identifies nodes with consecutive Stern values).
-- Reference: N. Calkin, H. S. Wilf, "Recounting the rationals",
-- Amer. Math. Monthly 107 (2000), 360–363.
module Rational.CalkinWilf where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Divisibility using (_∣_; ∣m∣n⇒∣m+n; ∣m+n∣m⇒∣n; ∣-refl)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injective)
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

Pair : Set
Pair = ℕ × ℕ

child : Bool → Pair → Pair
child false (a , b) = a , a + b
child true (a , b) = a + b , b

node : List Bool → Pair
node [] = 1 , 1
node (d ∷ ds) = child d (node ds)

Positive : Pair → Set
Positive (a , b) = 1 ≤ a × 1 ≤ b

CoprimePair : Pair → Set
CoprimePair (a , b) = Coprime a b

------------------------------------------------------------------------
-- Nodes are positive coprime pairs

node-positive : ∀ ds → Positive (node ds)
node-positive [] = s≤s z≤n , s≤s z≤n
node-positive (false ∷ ds) with node ds | node-positive ds
... | a , b | pa , pb = pa , ≤-trans pa (m≤m+n a b)
node-positive (true ∷ ds) with node ds | node-positive ds
... | a , b | pa , pb = ≤-trans pa (m≤m+n a b) , pb

-- gcd(a, a + b) = gcd(a, b) = gcd(a + b, b), via common divisors.
coprime-left : ∀ {a b} → Coprime a b → Coprime a (a + b)
coprime-left c (d∣a , d∣a+b) = c (d∣a , ∣m+n∣m⇒∣n d∣a+b d∣a)

coprime-right : ∀ {a b} → Coprime a b → Coprime (a + b) b
coprime-right {a} {b} c {d} (d∣a+b , d∣b) = c (∣m+n∣m⇒∣n (subst (d ∣_) (+-comm a b) d∣a+b) d∣b , d∣b)

uncoprime-left : ∀ {a b} → Coprime a (a + b) → Coprime a b
uncoprime-left c (d∣a , d∣b) = c (d∣a , ∣m∣n⇒∣m+n d∣a d∣b)

uncoprime-right : ∀ {a b} → Coprime (a + b) b → Coprime a b
uncoprime-right c (d∣a , d∣b) = c (∣m∣n⇒∣m+n d∣a d∣b , d∣b)

node-coprime : ∀ ds → CoprimePair (node ds)
node-coprime [] (d∣1 , _) = ∣1⇒≡1 d∣1
  where open import Data.Nat.Divisibility using (∣1⇒≡1)
node-coprime (false ∷ ds) = coprime-left (node-coprime ds)
node-coprime (true ∷ ds) = coprime-right (node-coprime ds)

------------------------------------------------------------------------
-- Injectivity

private
  -- (a, a + b) ≠ (c + d, d) for b, c ≥ 1: else d = c + d + b > d.
  left≢right : ∀ {a b c d} → 1 ≤ c → (a , a + b) ≡ (c + d , d) → ⊥
  left≢right {a} {b} {c} {d} pc e with ,-injective e
  ... | refl , q = <-irrefl refl (begin-strict
    d              <⟨ +-monoˡ-≤ d pc ⟩
    c + d          ≤⟨ m≤m+n (c + d) b ⟩
    c + d + b      ≡⟨ q ⟩
    d              ∎)
    where open ≤-Reasoning

  -- The root (1, 1) is no child: a child has an entry a + b ≥ 2.
  root≢child : ∀ d {p} → Positive p → node [] ≡ child d p → ⊥
  root≢child false {a , b} (pa , pb) e with ,-injective e
  ... | refl , q = <-irrefl q (+-monoʳ-≤ 1 pb)
  root≢child true {a , b} (pa , pb) e with ,-injective e
  ... | q , refl = <-irrefl q (+-monoˡ-≤ 1 pa)

  child-injective : ∀ d {p q} → child d p ≡ child d q → p ≡ q
  child-injective false {a , b} {c , d} e with ,-injective e
  ... | refl , q = cong (a ,_) (+-cancelˡ-≡ a b d q)
  child-injective true {a , b} {c , d} e with ,-injective e
  ... | q , refl = cong (_, b) (+-cancelʳ-≡ b a c q)

node-injective : ∀ ds es → node ds ≡ node es → ds ≡ es
node-injective [] [] _ = refl
node-injective [] (e ∷ es) eq = ⊥-elim (root≢child e (node-positive es) eq)
node-injective (d ∷ ds) [] eq = ⊥-elim (root≢child d (node-positive ds) (sym eq))
node-injective (false ∷ ds) (false ∷ es) eq = cong (false ∷_) (node-injective ds es (child-injective false eq))
node-injective (true ∷ ds) (true ∷ es) eq = cong (true ∷_) (node-injective ds es (child-injective true eq))
node-injective (false ∷ ds) (true ∷ es) eq =
  ⊥-elim (left≢right (proj₁ (node-positive es)) eq)
node-injective (true ∷ ds) (false ∷ es) eq =
  ⊥-elim (left≢right (proj₁ (node-positive ds)) (sym eq))

------------------------------------------------------------------------
-- Surjectivity: the subtractive Euclidean algorithm

private
  absurd : ∀ {m} → suc m ≤ 0 → ⊥
  absurd ()

  -- Removing a positive summand lowers the fuel.
  drop-left : ∀ {a b n} → 1 ≤ a → a + b ≤ suc n → b ≤ n
  drop-left {a} {b} pa bound = ≤-pred (≤-trans (+-monoˡ-≤ b pa) bound)

  drop-right : ∀ {a b n} → 1 ≤ b → a + b ≤ suc n → a ≤ n
  drop-right {a} {b} pb bound = ≤-pred (≤-trans (≤-trans (≤-reflexive (+-comm 1 a)) (+-monoʳ-≤ a pb)) bound)

-- Fuel n bounds a + b.
path′ : ∀ n a b → a + b ≤ n → 1 ≤ a → 1 ≤ b → Coprime a b → Σ (List Bool) λ ds → node ds ≡ (a , b)
path′ n a b bound pa pb c with <-cmp a b
path′ n a b bound pa pb c | tri≈ _ refl _ = [] , cong₂ _,_ (sym (c (∣-refl , ∣-refl))) (sym (c (∣-refl , ∣-refl)))
path′ zero a b bound pa pb c | tri< _ _ _ = ⊥-elim (absurd (≤-trans (+-monoˡ-≤ b pa) bound))
path′ zero a b bound pa pb c | tri> _ _ _ = ⊥-elim (absurd (≤-trans (+-monoˡ-≤ b pa) bound))
path′ (suc n) a b bound pa pb c | tri< a<b _ _
  with path′ n a (b ∸ a) (≤-trans (≤-reflexive (m+[n∸m]≡n (<⇒≤ a<b))) (drop-left pa bound))
              pa (m<n⇒0<n∸m a<b) (uncoprime-left (subst (Coprime a) (sym (m+[n∸m]≡n (<⇒≤ a<b))) c))
... | ds , e = false ∷ ds , trans (cong (child false) e) (cong (a ,_) (m+[n∸m]≡n (<⇒≤ a<b)))
path′ (suc n) a b bound pa pb c | tri> _ _ b<a
  with path′ n (a ∸ b) b (≤-trans (≤-reflexive (m∸n+n≡m (<⇒≤ b<a))) (drop-right pb bound))
              (m<n⇒0<n∸m b<a) pb (uncoprime-right (subst (λ x → Coprime x b) (sym (m∸n+n≡m (<⇒≤ b<a))) c))
... | ds , e = true ∷ ds , trans (cong (child true) e) (cong (_, b) (m∸n+n≡m (<⇒≤ b<a)))

path : ∀ a b → 1 ≤ a → 1 ≤ b → Coprime a b → List Bool
path a b pa pb c = proj₁ (path′ (a + b) a b ≤-refl pa pb c)

node-path : ∀ a b (pa : 1 ≤ a) (pb : 1 ≤ b) (c : Coprime a b) → node (path a b pa pb c) ≡ (a , b)
node-path a b pa pb c = proj₂ (path′ (a + b) a b ≤-refl pa pb c)
