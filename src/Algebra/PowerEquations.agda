{-# OPTIONS --safe --without-K #-}
-- Simultaneous power equations in an abelian group, reduced to one.
--
-- Additive notation: n·x is the n-fold sum. For a system
--   a·x = c,  b·x = d
-- take g = gcd(a, b) with a Bézout certificate over ℕ, u·a = g + v·b, and
-- cofactors a = a′·g, b = b′·g. Put e = u·c − v·d. Then
--   x solves the system  ⇔  g·x = e,  c = a′·e  and  d = b′·e   (`solves⇔`).
-- `necessary`: a solution has g·x = e (from u·c = (g + v·b)·x).
-- `sufficient`: g·x = e gives a·x = a′·e and b·x = b′·e.
-- The conditions c = a′·e, d = b′·e do not mention x; if one fails the
-- system has no solution (`obstruction`). So the system reduces to the
-- single equation g·x = e plus two checks. Multiplicatively: x^a = c,
-- x^b = d ⇔ x^g = c^u d^(−v) with compatibility conditions.
-- Iterating over a list of exponents handles finite systems.
-- Source: the absolute-shtuka reports (plan/reports/abs_shtuka), finite
-- ingredient "simultaneous power equations via Bézout"; standard algebra.
open import Algebra.Bundles using (AbelianGroup)
open import Data.Nat.Base using (ℕ; _*_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.PowerEquations {c ℓ} (G : AbelianGroup c ℓ)
  (a b g u v a′ b′ : ℕ) (bezout : u * a ≡ g + v * b) (a≡ : a ≡ a′ * g) (b≡ : b ≡ b′ * g) where

open AbelianGroup G renaming (_∙_ to _+ᴳ_; ε to 0ᴳ; _⁻¹ to -_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Properties.Monoid.Mult monoid using (×-congʳ; ×-congˡ; ×-homo-+; ×-assocˡ) renaming (_×_ to _·_)
open import Algebra.Properties.AbelianGroup G using ()
import Algebra.Properties.Group group as GP
open import Relation.Binary.Reasoning.Setoid setoid


e : Carrier → Carrier → Carrier
e c d = u · c +ᴳ - (v · d)

Solves : Carrier → Carrier → Carrier → Set ℓ
Solves c d x = a · x ≈ c × b · x ≈ d

private
  -- y + z ≈ w ⇒ y ≈ w − z
  move : ∀ {y z w} → y +ᴳ z ≈ w → y ≈ w +ᴳ - z
  move {y} {z} {w} h = begin
    y                   ≈⟨ sym (identityʳ y) ⟩
    y +ᴳ 0ᴳ             ≈⟨ ∙-congˡ (sym (inverseʳ z)) ⟩
    y +ᴳ (z +ᴳ - z)     ≈⟨ sym (assoc y z (- z)) ⟩
    (y +ᴳ z) +ᴳ - z     ≈⟨ ∙-congʳ h ⟩
    w +ᴳ - z ∎

necessary : ∀ {c d x} → Solves c d x → g · x ≈ e c d
necessary {c} {d} {x} (ax , bx) = move (begin
  g · x +ᴳ v · d            ≈⟨ ∙-congˡ (×-congʳ v (sym bx)) ⟩
  g · x +ᴳ v · (b · x)      ≈⟨ ∙-congˡ (×-assocˡ x v b) ⟩
  g · x +ᴳ (v * b) · x      ≈⟨ sym (×-homo-+ x g (v * b)) ⟩
  (g + v * b) · x           ≈⟨ ×-congˡ (P.sym bezout) ⟩
  (u * a) · x               ≈⟨ sym (×-assocˡ x u a) ⟩
  u · (a · x)               ≈⟨ ×-congʳ u ax ⟩
  u · c ∎)

private
  scaled : ∀ {x y} k k′ → k ≡ k′ * g → g · x ≈ y → k · x ≈ k′ · y
  scaled {x} {y} k k′ k≡ gx = begin
    k · x            ≈⟨ ×-congˡ k≡ ⟩
    (k′ * g) · x     ≈⟨ sym (×-assocˡ x k′ g) ⟩
    k′ · (g · x)     ≈⟨ ×-congʳ k′ gx ⟩
    k′ · y ∎

sufficient : ∀ {c d x} → g · x ≈ e c d → a · x ≈ a′ · e c d × b · x ≈ b′ · e c d
sufficient gx = scaled a a′ a≡ gx , scaled b b′ b≡ gx

Reduced : Carrier → Carrier → Carrier → Set ℓ
Reduced c d x = g · x ≈ e c d × c ≈ a′ · e c d × d ≈ b′ · e c d

solves⇔ : ∀ {c d x} → (Solves c d x → Reduced c d x) × (Reduced c d x → Solves c d x)
solves⇔ {c} {d} {x} =
  (λ s → let (ax , bx) = s; gx = necessary s; (ax′ , bx′) = sufficient {c} {d} gx in
     gx , trans (sym ax) ax′ , trans (sym bx) bx′) ,
  (λ (gx , c≈ , d≈) → let (ax′ , bx′) = sufficient {c} {d} gx in trans ax′ (sym c≈) , trans bx′ (sym d≈))

-- If a compatibility condition fails, the system has no solution.
obstruction : ∀ {c d} → ¬ (c ≈ a′ · e c d × d ≈ b′ · e c d) → ∀ x → ¬ Solves c d x
obstruction {c} {d} bad x s = let (gx , c≈ , d≈) = proj₁ solves⇔ s in bad (c≈ , d≈)
  where open import Data.Product.Base using (proj₁)
