{-# OPTIONS --safe --without-K #-}
-- Witt vectors of length two, through the ghost map.
--
-- For a prime p and any commutative ring, define on pairs
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − P_p(a₀, b₀)),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀b₀, a₀ᵖb₁ + b₀ᵖa₁ + p·a₁b₁),
-- with the carry polynomial P_p = ((x + y)ᵖ − xᵖ − yᵖ)/p of
-- `Algebra.SaitoCarry`. The ghost map w(a₀, a₁) = (a₀, a₀ᵖ + p·a₁) turns
-- both into coordinatewise operations:
--   w(a ⊕ b) = w(a) + w(b)                                   (`ghost-add`),
--   w(a ⊗ b) = w(a)·w(b)                                     (`ghost-mul`).
-- Over a ring without p-torsion the ghost map is injective, and the ring
-- laws of W₂ follow from those of the ghost ring; the identities above
-- hold in every commutative ring, because P_p has integer coefficients.
-- Both operations are commutative (`⊕-comm`, from the symmetry of P_p;
-- `⊗-comm`), and (0, 0) is the zero (`⊕-identityʳ`, since P_p(x, 0) = 0).
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445
-- (ghost components, length-two formulas).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Algebra.WittTwo {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (prime : Prime (suc n)) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Mult semiring renaming (_×_ to _·_) using (×-assoc-*; ×-congʳ)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-distrib-*)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_)
open import Algebra.SaitoCarry R prime using (p; carry; expansion)

W₂ : Set c
W₂ = Carrier × Carrier

_⊕_ _⊗_ : W₂ → W₂ → W₂
(a₀ , a₁) ⊕ (b₀ , b₁) = a₀ + b₀ , a₁ + b₁ - carry a₀ b₀
(a₀ , a₁) ⊗ (b₀ , b₁) = a₀ * b₀ , a₀ ^ p * b₁ + b₀ ^ p * a₁ + p · (a₁ * b₁)

-- Second ghost component a₀ᵖ + p·a₁ (the first is a₀).
ghost : W₂ → Carrier
ghost (a₀ , a₁) = a₀ ^ p + p · a₁

private
  P̂ : Carrier
  P̂ = p · 1#

  -- p·z = P̂·z.
  scale : ∀ z → p · z ≈ P̂ * z
  scale z = trans (×-congʳ p (sym (*-identityˡ z))) (sym (×-assoc-* p 1# z))

ghost-add : ∀ a b → ghost (a ⊕ b) ≈ ghost a + ghost b
ghost-add (a₀ , a₁) (b₀ , b₁) = begin
  (a₀ + b₀) ^ p + p · (a₁ + b₁ - carry a₀ b₀)
    ≈⟨ +-cong (expansion a₀ b₀) (scale _) ⟩
  b₀ ^ p + (p · carry a₀ b₀ + a₀ ^ p) + P̂ * (a₁ + b₁ - carry a₀ b₀)
    ≈⟨ +-congʳ (+-congˡ (+-congʳ (scale _))) ⟩
  b₀ ^ p + (P̂ * carry a₀ b₀ + a₀ ^ p) + P̂ * (a₁ + b₁ - carry a₀ b₀)
    ≈⟨ solve 6 (λ y x c k u v → y :+ (k :* c :+ x) :+ k :* (u :+ v :- c) := (x :+ k :* u) :+ (y :+ k :* v))
         refl (b₀ ^ p) (a₀ ^ p) (carry a₀ b₀) P̂ a₁ b₁ ⟩
  (a₀ ^ p + P̂ * a₁) + (b₀ ^ p + P̂ * b₁)
    ≈⟨ sym (+-cong (+-congˡ (scale a₁)) (+-congˡ (scale b₁))) ⟩
  ghost (a₀ , a₁) + ghost (b₀ , b₁) ∎

ghost-mul : ∀ a b → ghost (a ⊗ b) ≈ ghost a * ghost b
ghost-mul (a₀ , a₁) (b₀ , b₁) = begin
  (a₀ * b₀) ^ p + p · (a₀ ^ p * b₁ + b₀ ^ p * a₁ + p · (a₁ * b₁))
    ≈⟨ +-cong (^-distrib-* a₀ b₀ p) (trans (scale _) (*-congˡ (+-congˡ (scale _)))) ⟩
  a₀ ^ p * b₀ ^ p + P̂ * (a₀ ^ p * b₁ + b₀ ^ p * a₁ + P̂ * (a₁ * b₁))
    ≈⟨ solve 5 (λ x y k u v → x :* y :+ k :* (x :* v :+ y :* u :+ k :* (u :* v)) := (x :+ k :* u) :* (y :+ k :* v))
         refl (a₀ ^ p) (b₀ ^ p) P̂ a₁ b₁ ⟩
  (a₀ ^ p + P̂ * a₁) * (b₀ ^ p + P̂ * b₁)
    ≈⟨ sym (*-cong (+-congˡ (scale a₁)) (+-congˡ (scale b₁))) ⟩
  ghost (a₀ , a₁) * ghost (b₀ , b₁) ∎

------------------------------------------------------------------------
-- Commutativity, and (0, 0) as the zero.

open import Algebra.SaitoCarry R prime using (symmetric)

⊕-comm : ∀ a b → proj₁ (a ⊕ b) ≈ proj₁ (b ⊕ a) × proj₂ (a ⊕ b) ≈ proj₂ (b ⊕ a)
⊕-comm (a₀ , a₁) (b₀ , b₁) = +-comm a₀ b₀ , +-cong (+-comm a₁ b₁) (-‿cong (symmetric a₀ b₀))

⊗-comm : ∀ a b → proj₁ (a ⊗ b) ≈ proj₁ (b ⊗ a) × proj₂ (a ⊗ b) ≈ proj₂ (b ⊗ a)
⊗-comm (a₀ , a₁) (b₀ , b₁) = *-comm a₀ b₀ , +-cong (+-comm _ _) (×-congʳ p (*-comm a₁ b₁))

open import Algebra.SaitoCarry R prime using (carry-zeroʳ)

⊕-identityʳ : ∀ a → proj₁ (a ⊕ (0# , 0#)) ≈ proj₁ a × proj₂ (a ⊕ (0# , 0#)) ≈ proj₂ a
⊕-identityʳ (a₀ , a₁) = +-identityʳ a₀ ,
  trans (+-cong (+-identityʳ a₁) (-‿cong (carry-zeroʳ a₀)))
    (trans (+-congˡ (sym (-0≈0))) (+-identityʳ a₁))
  where
  -0≈0 : 0# ≈ - 0#
  -0≈0 = sym (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))
