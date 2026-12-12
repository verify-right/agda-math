{-# OPTIONS --safe --without-K #-}
-- Reciprocity of Krawtchouk values.
--
--   C(n, i)·K_j(i) = C(n, j)·K_i(j)                          (`reciprocity`),
-- with K_j(i) = K(i, n − i, j). Both sides equal
--   Σ_{|x| = i} Σ_{|v| = j} (−1)^{|x ∧ v|},
-- which is symmetric in (x, v): summing over v first gives Σ_{|x|=i} K_j(|x|)
-- by `Probability.Krawtchouk.character`, and summing over x first gives
-- Σ_{|v|=j} K_i(|v|).
-- Reference: MacWilliams–Sloane, Ch. 5 §7 (Krawtchouk polynomials,
-- reciprocity relation).
module Combinatorics.KrawtchoukReciprocity where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; _≡ᵇ_; _∸_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (Vector; weight; zeros; common; vectors; odd; choose; count; fixed-weight-count; weight-cong)
open import Probability.Krawtchouk using (Σ; sgn; signed; K; character)

private
  Σ-cong : ∀ {X : Set} {f g : X → ℤ} → (∀ x → f x ≡ g x) → ∀ xs → Σ f xs ≡ Σ g xs
  Σ-cong e [] = refl
  Σ-cong e (x ∷ xs) = cong₂ ℤ._+_ (e x) (Σ-cong e xs)

  Σ-zero : ∀ {X : Set} xs → Σ {X} (λ _ → 0ℤ) xs ≡ 0ℤ
  Σ-zero [] = refl
  Σ-zero (x ∷ xs) = trans (ZP.+-identityˡ _) (Σ-zero xs)

  Σ-+ : ∀ {X : Set} (f g : X → ℤ) xs → Σ (λ x → f x ℤ.+ g x) xs ≡ Σ f xs ℤ.+ Σ g xs
  Σ-+ f g [] = refl
  Σ-+ f g (x ∷ xs) = trans (cong (λ t → f x ℤ.+ g x ℤ.+ t) (Σ-+ f g xs)) (shuffle (f x) (g x) (Σ f xs) (Σ g xs))
    where
    shuffle : ∀ a b c d → a ℤ.+ b ℤ.+ (c ℤ.+ d) ≡ a ℤ.+ c ℤ.+ (b ℤ.+ d)
    shuffle = Data.Integer.Tactic.RingSolver.solve-∀
      where import Data.Integer.Tactic.RingSolver

  Σ-swap : ∀ {X Y : Set} (f : X → Y → ℤ) xs ys → Σ (λ x → Σ (f x) ys) xs ≡ Σ (λ y → Σ (λ x → f x y) xs) ys
  Σ-swap f [] ys = sym (Σ-zero ys)
  Σ-swap f (x ∷ xs) ys = trans (cong (λ t → Σ (f x) ys ℤ.+ t) (Σ-swap f xs ys)) (sym (Σ-+ (f x) _ ys))

  count-Σ : ∀ {X : Set} (p : X → Bool) xs → + count p xs ≡ Σ (λ x → if p x then 1ℤ else 0ℤ) xs
  count-Σ p [] = refl
  count-Σ p (x ∷ xs) with p x
  ... | true = trans (ZP.pos-+ 1 (count p xs)) (cong (λ t → 1ℤ ℤ.+ t) (count-Σ p xs))
  ... | false = trans (count-Σ p xs) (sym (ZP.+-identityˡ _))

  -- |x ∧ v| = |v ∧ x|.
  common-comm : ∀ {n} (x v : Vector n) → common x v ≡ common v x
  common-comm x v = weight-cong (λ i → Data.Bool.Properties.∧-comm (x i) (v i))
    where import Data.Bool.Properties

  -- Σ_{|x| = i} g(x) with g depending only on |x|: C(n, i)·h(i).
  layer : ∀ n i (h : ℕ → ℕ → ℤ) →
    Σ (λ x → if weight x ≡ᵇ i then h (weight x) (zeros x) else 0ℤ) (vectors n) ≡ + choose n i * h i (n ∸ i)
  layer n i h = begin
    Σ (λ x → if weight x ≡ᵇ i then h (weight x) (zeros x) else 0ℤ) (vectors n)
      ≡⟨ Σ-cong (λ x → pick x (weight x ≡ᵇ i) refl) (vectors n) ⟩
    Σ (λ x → (if weight x ≡ᵇ i then 1ℤ else 0ℤ) * h i (n ∸ i)) (vectors n)
      ≡⟨ Σ-mulʳ (h i (n ∸ i)) _ (vectors n) ⟩
    Σ (λ x → if weight x ≡ᵇ i then 1ℤ else 0ℤ) (vectors n) * h i (n ∸ i)
      ≡⟨ cong (_* h i (n ∸ i)) (trans (sym (count-Σ (λ x → weight x ≡ᵇ i) (vectors n))) (cong +_ (fixed-weight-count n i))) ⟩
    + choose n i * h i (n ∸ i) ∎
    where
    open ≡-Reasoning
    Σ-mulʳ : ∀ {X : Set} c (f : X → ℤ) xs → Σ (λ x → f x * c) xs ≡ Σ f xs * c
    Σ-mulʳ c f [] = refl
    Σ-mulʳ c f (x ∷ xs) = trans (cong (λ t → f x * c ℤ.+ t) (Σ-mulʳ c f xs)) (sym (ZP.*-distribʳ-+ c (f x) _))
    zeros-of : ∀ {n} (x : Vector n) → weight x ≡ i → zeros x ≡ n ∸ i
    zeros-of {n} x refl = sym (trans (cong (_∸ weight x) (sym (weight+zeros x))) (NP.m+n∸m≡n (weight x) (zeros x)))
      where
      weight+zeros : ∀ {n} (x : Vector n) → weight x ℕ.+ zeros x ≡ n
      weight+zeros {ℕ.zero} x = refl
      weight+zeros {ℕ.suc n} x with x Data.Fin.Base.zero
      ... | true = cong ℕ.suc (weight+zeros (λ i → x (Data.Fin.Base.suc i)))
      ... | false = trans (NP.+-suc _ _) (cong ℕ.suc (weight+zeros (λ i → x (Data.Fin.Base.suc i))))
      import Data.Fin.Base
    pick : ∀ x b → (weight x ≡ᵇ i) ≡ b → (if b then h (weight x) (zeros x) else 0ℤ) ≡ (if b then 1ℤ else 0ℤ) * h i (n ∸ i)
    pick x true e = trans (cong₂ h (NP.≡ᵇ⇒≡ (weight x) i (subst Data.Bool.T (sym e) _)) (zeros-of x (NP.≡ᵇ⇒≡ (weight x) i (subst Data.Bool.T (sym e) _))))
      (sym (ZP.*-identityˡ _))
      where import Data.Bool
    pick x false e = sym (ZP.*-zeroˡ (h i (n ∸ i)))

  -- Σ_{|x|=i} Σ_{|v|=j} χ(x, v), summed over v first.
  double : ∀ n i j → Σ (λ x → if weight x ≡ᵇ i then signed x j else 0ℤ) (vectors n) ≡ + choose n i * K i (n ∸ i) j
  double n i j = trans (Σ-cong (λ x → cong (λ t → if weight x ≡ᵇ i then t else 0ℤ) (character x j)) (vectors n))
    (layer n i (λ a z → K a z j))

reciprocity : ∀ n i j → + choose n i * K i (n ∸ i) j ≡ + choose n j * K j (n ∸ j) i
reciprocity n i j = begin
  + choose n i * K i (n ∸ i) j
    ≡⟨ sym (double n i j) ⟩
  Σ (λ x → if weight x ≡ᵇ i then signed x j else 0ℤ) (vectors n)
    ≡⟨ Σ-cong (λ x → inner x) (vectors n) ⟩
  Σ (λ x → Σ (λ v → F x v) (vectors n)) (vectors n)
    ≡⟨ Σ-swap F (vectors n) (vectors n) ⟩
  Σ (λ v → Σ (λ x → F x v) (vectors n)) (vectors n)
    ≡⟨ Σ-cong (λ v → sym (inner′ v)) (vectors n) ⟩
  Σ (λ v → if weight v ≡ᵇ j then signed v i else 0ℤ) (vectors n)
    ≡⟨ double n j i ⟩
  + choose n j * K j (n ∸ j) i ∎
  where
  open ≡-Reasoning
  G : Bool → Bool → ℤ → ℤ
  G a b s = if a then (if b then s else 0ℤ) else 0ℤ
  G-false : ∀ a s → G a false s ≡ 0ℤ
  G-false true s = refl
  G-false false s = refl
  F : Vector n → Vector n → ℤ
  F x v = G (weight x ≡ᵇ i) (weight v ≡ᵇ j) (sgn (odd (common x v)))
  inner : ∀ x → (if weight x ≡ᵇ i then signed x j else 0ℤ) ≡ Σ (λ v → F x v) (vectors n)
  inner x with weight x ≡ᵇ i
  ... | true = refl
  ... | false = sym (Σ-zero (vectors n))
  inner′ : ∀ v → (if weight v ≡ᵇ j then signed v i else 0ℤ) ≡ Σ (λ x → F x v) (vectors n)
  inner′ v with weight v ≡ᵇ j
  ... | true = Σ-cong (λ x → flip x) (vectors n)
    where
    flip : ∀ x → (if weight x ≡ᵇ i then sgn (odd (common v x)) else 0ℤ) ≡ G (weight x ≡ᵇ i) true (sgn (odd (common x v)))
    flip x = on (weight x ≡ᵇ i)
      where
      s = sgn (odd (common x v))
      on : ∀ a → (if a then sgn (odd (common v x)) else 0ℤ) ≡ G a true s
      on true = cong (λ c → sgn (odd c)) (common-comm v x)
      on false = refl
  ... | false = sym (trans (Σ-cong (λ x → zero-in x) (vectors n)) (Σ-zero (vectors n)))
    where
    zero-in : ∀ x → G (weight x ≡ᵇ i) false (sgn (odd (common x v))) ≡ 0ℤ
    zero-in x = G-false (weight x ≡ᵇ i) (sgn (odd (common x v)))
