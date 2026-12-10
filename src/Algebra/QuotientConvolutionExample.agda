{-# OPTIONS --safe --without-K #-}
-- ℤ/4 → ℤ/2 (reduction mod 2). For p = (1/2, 1/2, 0, 0) and
-- q = (0, 1, 0, 0), the parity of the sum has law (1/2, 1/2) computed
-- either way (`direct`, `quotient`).
module Algebra.QuotientConvolutionExample where

open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

_⊕_ _⊖_ : Fin 4 → Fin 4 → Fin 4
0F ⊕ y = y
1F ⊕ 0F = 1F
1F ⊕ 1F = 2F
1F ⊕ 2F = 3F
1F ⊕ 3F = 0F
2F ⊕ 0F = 2F
2F ⊕ 1F = 3F
2F ⊕ 2F = 0F
2F ⊕ 3F = 1F
3F ⊕ 0F = 3F
3F ⊕ 1F = 0F
3F ⊕ 2F = 1F
3F ⊕ 3F = 2F
z ⊖ 0F = z
z ⊖ 1F = z ⊕ 3F
z ⊖ 2F = z ⊕ 2F
z ⊖ 3F = z ⊕ 1F

cancel : ∀ z y → (z ⊖ y) ⊕ y ≡ z
cancel 0F 0F = refl
cancel 0F 1F = refl
cancel 0F 2F = refl
cancel 0F 3F = refl
cancel 1F 0F = refl
cancel 1F 1F = refl
cancel 1F 2F = refl
cancel 1F 3F = refl
cancel 2F 0F = refl
cancel 2F 1F = refl
cancel 2F 2F = refl
cancel 2F 3F = refl
cancel 3F 0F = refl
cancel 3F 1F = refl
cancel 3F 2F = refl
cancel 3F 3F = refl

shift : ∀ y (f : Fin 4 → ℚ) → f (0F ⊖ y) + (f (1F ⊖ y) + (f (2F ⊖ y) + (f (3F ⊖ y) + 0ℚ))) ≡ f 0F + (f 1F + (f 2F + (f 3F + 0ℚ)))
shift 0F f = refl
shift 1F f = r (f 0F) (f 1F) (f 2F) (f 3F)
  where r : ∀ a b c d → d + (a + (b + (c + 0ℚ))) ≡ a + (b + (c + (d + 0ℚ)))
        r = solve-∀
shift 2F f = r (f 0F) (f 1F) (f 2F) (f 3F)
  where r : ∀ a b c d → c + (d + (a + (b + 0ℚ))) ≡ a + (b + (c + (d + 0ℚ)))
        r = solve-∀
shift 3F f = r (f 0F) (f 1F) (f 2F) (f 3F)
  where r : ∀ a b c d → b + (c + (d + (a + 0ℚ))) ≡ a + (b + (c + (d + 0ℚ)))
        r = solve-∀

_⊕′_ : Fin 2 → Fin 2 → Fin 2
0F ⊕′ b = b
1F ⊕′ 0F = 1F
1F ⊕′ 1F = 0F

move : ∀ a b c → _
move = λ a b c → lemma a b c
  where
  open import Relation.Nullary using (does)
  open import Data.Fin.Properties using (_≟_)
  lemma : ∀ a b c → does (a ⊕′ b ≟ c) ≡ does (a ≟ c ⊕′ b)
  lemma 0F 0F 0F = refl
  lemma 0F 0F 1F = refl
  lemma 0F 1F 0F = refl
  lemma 0F 1F 1F = refl
  lemma 1F 0F 0F = refl
  lemma 1F 0F 1F = refl
  lemma 1F 1F 0F = refl
  lemma 1F 1F 1F = refl

π : Fin 4 → Fin 2
π 0F = 0F
π 1F = 1F
π 2F = 0F
π 3F = 1F

hom : ∀ u y → π (u ⊕ y) ≡ π u ⊕′ π y
hom 0F 0F = refl
hom 0F 1F = refl
hom 0F 2F = refl
hom 0F 3F = refl
hom 1F 0F = refl
hom 1F 1F = refl
hom 1F 2F = refl
hom 1F 3F = refl
hom 2F 0F = refl
hom 2F 1F = refl
hom 2F 2F = refl
hom 2F 3F = refl
hom 3F 0F = refl
hom 3F 1F = refl
hom 3F 2F = refl
hom 3F 3F = refl

open import Algebra.QuotientConvolution QP.+-*-commutativeRing _⊕_ _⊖_ cancel shift _⊕′_ _⊕′_ move π hom

p q : Fin 4 → ℚ
p 0F = ½
p 1F = ½
p _ = 0ℚ
q 1F = 1ℚ
q _ = 0ℚ

direct : push (conv _⊖_ p q) 0F ≡ ½
direct = refl

quotient : conv _⊕′_ (push p) (push q) 0F ≡ ½
quotient = refl
