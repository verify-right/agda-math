{-# OPTIONS --safe --without-K #-}
-- x^(Q−1) = 1 exactly when x ≠ 0 and x^Q = x.
--
-- In a field (here: a commutative ring with ≡, 1 ≠ 0 and inverses of
-- nonzero elements) and for Q = q + 2 ≥ 2:
--   x^(Q−1) = 1  ⟹  x ≠ 0 and x^Q = x                  (`pred⇒`),
--   x ≠ 0 and x^Q = x  ⟹  x^(Q−1) = 1                   (`⇒pred`),
-- by x^Q = x·x^(Q−1) and cancellation of x ≠ 0.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean,
--   `pow_pred_eq_one_iff` (direct port; inverses explicit).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Algebra.FieldPowers {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

F : CommutativeRing _ _
F = record { isCommutativeRing = isField }
open CommutativeRing F using (_+_; _*_; 0#; 1#; semiring; *-identityʳ; *-identityˡ; zeroˡ; *-assoc; *-comm)
open import Algebra.Properties.Semiring.Exp semiring public using (_^_)

pred⇒ : ∀ q x → x ^ suc q ≡ 1# → x ≢ 0# × x ^ suc (suc q) ≡ x
pred⇒ q x e = nonzero , trans (cong (x *_) e) (*-identityʳ x)
  where
  nonzero : x ≢ 0#
  nonzero refl = 1≢0 (trans (sym e) (zeroˡ _))

⇒pred : ∀ q x → x ≢ 0# → x ^ suc (suc q) ≡ x → x ^ suc q ≡ 1#
⇒pred q x x≢0 e = trans (sym (*-identityˡ _)) (trans (cong (_* (x ^ suc q)) (sym yx))
  (trans (*-assoc y x _) (trans (cong (y *_) e) yx)))
  where
  y = proj₁ (inverse x x≢0)
  yx : y * x ≡ 1#
  yx = trans (*-comm y x) (proj₂ (inverse x x≢0))
