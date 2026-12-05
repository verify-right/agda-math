{-# OPTIONS --safe --without-K #-}
-- Gauss sums over the local ring R = F₂[x]/(x³): counterexamples to
-- Kolekar, "On the Distance Distribution of Reed-Muller Codes",
-- arXiv:2601.18691v1, Lemma 5.2 and Proposition 5.4.
--
-- Elements are c₀ + c₁x + c₂x²; units are 1 + ax + bx². Take the
-- multiplicative character χ(1 + ax + bx²) = (−1)^a and the additive
-- character ψ(c₀ + c₁x + c₂x²) = (−1)^c₂, both nontrivial, with zero
-- additive pairing radical. Then
--   * G(χ, ψ) = Σ_u χ(u)ψ(u) = 1 − 1 − 1 + 1 = 0 (`gauss`), so |G|² = 0,
--     while Proposition 5.4 predicts |R| = 8;
--   * for c = 1 + x, exactly two units u have ψ((c − 1)u) = 1
--     (`two-units`), while Lemma 5.2 predicts none.
-- The corrected identity
--   |G|² = |R|·Σ_{c ∈ R×, c − 1 ∈ K} χ(c) − |m|·Σ_{c ∈ R×, c − 1 ∈ J} χ(c),
-- K = {a : ψ(aR) = 1}, J = {a : ψ(am) = 1}, gives 8·1 − 4·2 = 0 here
-- (`corrected`): K = 0, J = (x²), and χ = 1 on 1 + (x²).
module Ring.TruncatedGaussSum where

open import Data.Bool.Base using (Bool; true; false; _xor_; _∧_; if_then_else_)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _*_)
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- c₀ + c₁x + c₂x².
record R : Set where
  constructor ⟨_,_,_⟩
  field c₀ c₁ c₂ : Bool
open R

_⊕_ : R → R → R
⟨ a₀ , a₁ , a₂ ⟩ ⊕ ⟨ b₀ , b₁ , b₂ ⟩ = ⟨ a₀ xor b₀ , a₁ xor b₁ , a₂ xor b₂ ⟩

_⊗_ : R → R → R
⟨ a₀ , a₁ , a₂ ⟩ ⊗ ⟨ b₀ , b₁ , b₂ ⟩ =
  ⟨ a₀ ∧ b₀ , (a₀ ∧ b₁) xor (a₁ ∧ b₀) , ((a₀ ∧ b₂) xor (a₁ ∧ b₁)) xor (a₂ ∧ b₀) ⟩

sign : Bool → ℤ
sign false = + 1
sign true = - (+ 1)

sum : List ℤ → ℤ
sum = foldr _+_ (+ 0)

units : List R
units = ⟨ true , false , false ⟩ ∷ ⟨ true , true , false ⟩ ∷ ⟨ true , false , true ⟩ ∷ ⟨ true , true , true ⟩ ∷ []

χ ψ : R → ℤ
χ u = sign (c₁ u)
ψ u = sign (c₂ u)

gauss : sum (map (λ u → χ u * ψ u) units) ≡ + 0
gauss = refl

x : R
x = ⟨ false , true , false ⟩

-- c − 1 = x for c = 1 + x.
two-units : sum (map (λ u → if c₂ (x ⊗ u) then + 0 else + 1) units) ≡ + 2
two-units = refl

-- |R|·Σ_{c−1 ∈ K} χ(c) − |m|·Σ_{c−1 ∈ J} χ(c) with K = {0}, J = {0, x²}.
corrected : + 8 * χ ⟨ true , false , false ⟩ + - (+ 4 * (χ ⟨ true , false , false ⟩ + χ ⟨ true , false , true ⟩)) ≡ + 0
corrected = refl

------------------------------------------------------------------------
-- arXiv:2601.18691v1, §2: in S = F₂[x, y]/(x, y)², x + y is not a monomial
-- times a unit. Elements a + bx + cy; units have a = 1; x·u = x and
-- y·u = y for every unit u, and 1·u is a unit.

record S : Set where
  constructor ⟪_,_,_⟫
  field s₀ s₁ s₂ : Bool

mulS : S → S → S
mulS ⟪ a₀ , a₁ , a₂ ⟫ ⟪ b₀ , b₁ , b₂ ⟫ = ⟪ a₀ ∧ b₀ , (a₀ ∧ b₁) xor (a₁ ∧ b₀) , (a₀ ∧ b₂) xor (a₂ ∧ b₀) ⟫

unitsS monomials : List S
unitsS = ⟪ true , false , false ⟫ ∷ ⟪ true , true , false ⟫ ∷ ⟪ true , false , true ⟫ ∷ ⟪ true , true , true ⟫ ∷ []
monomials = ⟪ true , false , false ⟫ ∷ ⟪ false , true , false ⟫ ∷ ⟪ false , false , true ⟫ ∷ []

is-x+y : S → Bool
is-x+y ⟪ false , true , true ⟫ = true
is-x+y _ = false

open import Data.List.Base using (concatMap; any)

not-monomial-times-unit : any is-x+y (concatMap (λ m → map (mulS m) unitsS) monomials) ≡ false
not-monomial-times-unit = refl
