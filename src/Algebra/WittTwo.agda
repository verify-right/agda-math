{-# OPTIONS --safe --without-K #-}
-- Witt vectors of length two, through the ghost map.
--
-- For a prime p and any commutative ring, define on pairs
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − P_p(a₀, b₀)),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀b₀, a₀ᵖb₁ + b₀ᵖa₁ + p·a₁b₁),
-- with the carry polynomial P_p = ((x + y)ᵖ − xᵖ − yᵖ)/p of
-- `Algebra.SaitoCarry`. The ghost map w(a₀, a₁) = (a₀, a₀ᵖ + p·a₁) turns
-- both into coordinatewise operations:
--   w(a ⊕ b) = w(a) + w(b)                                   (`ghost-⊕`),
--   w(a ⊗ b) = w(a)·w(b)                                     (`ghost-⊗`).
-- The operations are those of Algebra.WittPairs for the carry P_p
-- (`isCarry`). In every commutative ring this gives all laws of a
-- commutative ring except associativity of ⊕, which is the cocycle
-- identity of P_p.
-- Multiplied by p, the cocycle identity
-- p·(P(a, b) + P(a + b, c)) = p·(P(b, c) + P(a, b + c)) holds in every
-- commutative ring (`cocycle-p`). Without p-torsion it gives the cocycle
-- identity itself and the commutative ring W₂(R) (`TorsionFree.witt-ring`);
-- the ghost map is then injective (`TorsionFree.ghost-injective`).
-- The cocycle identity in a ring with p-torsion is not formalized here.
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445
-- (ghost components, length-two formulas).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Algebra.WittTwo {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (prime : Prime (suc n)) where

open CommutativeRing R
open import Algebra.WittPairs R public using (W; ⟨_,_⟩; w₀; w₁; _≋_)
open import Algebra.WittPairs R using (IsCarry; Cocycle; module Operations; module Ring)
open import Data.Product.Base using (proj₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Mult semiring renaming (_×_ to _·_) using (×-assoc-*; ×-congʳ)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-congˡ)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-distrib-*)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_)
open import Algebra.SaitoCarry R prime using (p; carry; expansion; symmetric; carry-zeroʳ; carry-cong; homogeneous)

private
  P̂ : Carrier
  P̂ = p · 1#

  -- p·z = P̂·z.
  scale : ∀ z → p · z ≈ P̂ * z
  scale z = trans (×-congʳ p (sym (*-identityˡ z))) (sym (×-assoc-* p 1# z))

  one-pow : ∀ k → 1# ^ k ≈ 1#
  one-pow ℕ.zero = refl
  one-pow (suc k) = trans (*-identityˡ _) (one-pow k)

isCarry : IsCarry P̂ (_^ p) carry
isCarry = record
  { Φ-cong = ^-congˡ p
  ; Φ-* = λ a b → ^-distrib-* a b p
  ; Φ-1 = one-pow p
  ; Φ-+ = λ a b → trans (expansion a b) (trans (+-congˡ (+-congʳ (scale _)))
      (solve 3 (λ x y c → y :+ (c :+ x) := x :+ y :+ c) refl (a ^ p) (b ^ p) (P̂ * carry a b)))
  ; P-cong = carry-cong
  ; P-comm = symmetric
  ; P-zero = λ a → trans (symmetric 0# a) (carry-zeroʳ a)
  ; P-scale = homogeneous
  }

open Operations isCarry public

------------------------------------------------------------------------
-- The carry cocycle, and associativity without p-torsion.

-- p·(P(a, b) + P(a + b, c)) = p·(P(b, c) + P(a, b + c)): both are
-- (a + b + c)ᵖ − aᵖ − bᵖ − cᵖ.
cocycle-p : ∀ a b c → p · (carry a b + carry (a + b) c) ≈ p · (carry b c + carry a (b + c))
cocycle-p a b c = begin
  p · (carry a b + carry (a + b) c)
    ≈⟨ trans (scale _) (distribˡ P̂ _ _) ⟩
  u + u′
    ≈⟨ solve 6 (λ x y z u u′ k → u :+ u′ := (z :+ (u′ :+ (y :+ (u :+ x)))) :- (x :+ y :+ z))
         refl (a ^ p) (b ^ p) (c ^ p) u u′ 0# ⟩
  (c ^ p + (u′ + (b ^ p + (u + a ^ p)))) - (a ^ p + b ^ p + c ^ p)
    ≈⟨ +-congʳ (trans (sym left) right) ⟩
  ((c ^ p + (v + b ^ p)) + (v′ + a ^ p)) - (a ^ p + b ^ p + c ^ p)
    ≈⟨ solve 6 (λ x y z v v′ k → (z :+ (v :+ y)) :+ (v′ :+ x) :- (x :+ y :+ z) := v :+ v′)
         refl (a ^ p) (b ^ p) (c ^ p) v v′ 0# ⟩
  v + v′
    ≈⟨ sym (trans (scale _) (distribˡ P̂ _ _)) ⟩
  p · (carry b c + carry a (b + c)) ∎
  where
  S = (a + b + c) ^ p
  u = P̂ * carry a b
  u′ = P̂ * carry (a + b) c
  v = P̂ * carry b c
  v′ = P̂ * carry a (b + c)
  -- S = c^p + (P̂·P(a+b, c) + (b^p + (P̂·P(a, b) + a^p)))
  left : S ≈ c ^ p + (P̂ * carry (a + b) c + (b ^ p + (P̂ * carry a b + a ^ p)))
  left = trans (expansion (a + b) c) (+-congˡ (+-cong (scale _) (trans (expansion a b) (+-congˡ (+-congʳ (scale _))))))
  -- S = (c^p + (P̂·P(b, c) + b^p)) + P̂·P(a, b + c) + a^p, via a + (b + c).
  right : S ≈ (c ^ p + (P̂ * carry b c + b ^ p)) + (P̂ * carry a (b + c) + a ^ p)
  right = trans (^-congˡ p (+-assoc a b c)) (trans (expansion a (b + c))
    (+-cong (trans (expansion b c) (+-congˡ (+-congʳ (scale _)))) (+-congʳ (scale _))))

module TorsionFree (torsion-free : ∀ x → p · x ≈ 0# → x ≈ 0#) where

  private
    p-cancel : ∀ {x y} → p · x ≈ p · y → x ≈ y
    p-cancel {x} {y} e = trans (solve 2 (λ x y → x := (x :- y) :+ y) refl x y)
      (trans (+-congʳ (torsion-free _ (begin
        p · (x - y)      ≈⟨ trans (scale _) (solve 3 (λ k l r → k :* (l :- r) := k :* l :- k :* r) refl P̂ x y) ⟩
        P̂ * x - P̂ * y    ≈⟨ +-congʳ (trans (sym (scale x)) (trans e (scale y))) ⟩
        P̂ * y - P̂ * y    ≈⟨ -‿inverseʳ _ ⟩
        0# ∎))) (+-identityˡ y))

  cocycle : Cocycle carry
  cocycle a b c = p-cancel (cocycle-p a b c)

  open Ring isCarry cocycle public using (⊕-assoc; witt-isCommutativeRing; witt-ring)

  -- The ghost map is injective on pairs with equal first coordinate.
  ghost-injective : ∀ x y → w₀ x ≈ w₀ y → proj₂ (ghost x) ≈ proj₂ (ghost y) → w₁ x ≈ w₁ y
  ghost-injective ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ e₀ e = p-cancel (trans (scale a₁) (trans (+-cancelˡ (a₀ ^ p) _ _
    (trans e (+-congʳ (^-congˡ p (sym e₀))))) (sym (scale b₁))))
    where open import Algebra.Properties.Group +-group using () renaming (∙-cancelˡ to +-cancelˡ)
