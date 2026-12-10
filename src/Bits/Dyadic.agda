{-# OPTIONS --safe --without-K #-}
-- Dyadic matrices: square matrices indexed by 𝔽₂ⁿ whose (x, y) entry
-- depends only on x ⊕ y, D_h x y = h (x ⊕ y). Entries lie in any
-- commutative ring. Results:
--   * D_h is symmetric (`symmetric`) and has first row h (`signature`);
--   * D_h · D_g = D_(h ⋆ g) with the XOR convolution ⋆ of `Bits.Walsh`
--     (`mul`), and h ⋆ g = g ⋆ h, so dyadic matrices commute (`commute`);
--   * every Walsh character χ_u is an eigenvector of D_h with eigenvalue
--     the Walsh coefficient W h u (`eigenvector`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/DyadicCode/DyadicMatrix.lean,
--   `InformationTheory.DyadicMatrix.apply_comm`, `DyadicMatrix.symm`,
--   `DyadicMatrix.mul_toMatrix_isDyadic`, `DyadicMatrix.instCommRing`
--   (commutativity of the product) — generalized from 𝔽₂ to commutative
--   rings. `eigenvector` is the standard diagonalization of the group
--   algebra of 𝔽₂ⁿ by characters, not stated in the source.
-- Reference: R. Misoczki, P. S. L. M. Barreto, "Compact McEliece keys from
-- Goppa codes", SAC 2009, LNCS 5867, §3, doi:10.1007/978-3-642-05445-7_24.
open import Algebra.Bundles using (CommutativeRing)
module Bits.Dyadic {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Bool.Properties using (xor-comm; xor-assoc)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Bits.Walsh R

Dyadic : ∀ {n} → (Bits n → Carrier) → Bits n → Bits n → Carrier
Dyadic h x y = h (x ⊕ y)

-- Matrix product over 𝔽₂ⁿ.
_·_ : ∀ {n} → (Bits n → Bits n → Carrier) → (Bits n → Bits n → Carrier) → Bits n → Bits n → Carrier
(A · B) x y = Σ (λ z → A x z * B z y)

------------------------------------------------------------------------
-- XOR laws on vectors

⊕-comm : ∀ {n} (x y : Bits n) → x ⊕ y P.≡ y ⊕ x
⊕-comm [] [] = P.refl
⊕-comm (a ∷ x) (b ∷ y) = P.cong₂ _∷_ (xor-comm a b) (⊕-comm x y)

⊕-assoc : ∀ {n} (x y z : Bits n) → (x ⊕ y) ⊕ z P.≡ x ⊕ (y ⊕ z)
⊕-assoc [] [] [] = P.refl
⊕-assoc (a ∷ x) (b ∷ y) (c ∷ z) = P.cong₂ _∷_ (xor-assoc a b c) (⊕-assoc x y z)

------------------------------------------------------------------------
-- Results

zeros : ∀ {n} → Bits n
zeros {ℕ.zero} = []
zeros {ℕ.suc n} = false ∷ zeros

⊕-identityˡ : ∀ {n} (x : Bits n) → zeros ⊕ x P.≡ x
⊕-identityˡ [] = P.refl
⊕-identityˡ (a ∷ x) = P.cong (a ∷_) (⊕-identityˡ x)

⊕-cancel-front : ∀ {n} (x y : Bits n) → x ⊕ (y ⊕ x) P.≡ y
⊕-cancel-front x y = P.trans (P.cong (x ⊕_) (⊕-comm y x)) (P.trans (P.sym (⊕-assoc x x y))
  (P.trans (P.cong (_⊕ y) (P.trans (P.cong (_⊕ x) (P.sym (⊕-identityˡ x))) (⊕-cancel zeros x)))
           (⊕-identityˡ y)))

signature : ∀ {n} (h : Bits n → Carrier) y → Dyadic h zeros y ≈ h y
signature h y = reflexive (P.cong h (⊕-identityˡ y))

symmetric : ∀ {n} (h : Bits n → Carrier) x y → Dyadic h x y ≈ Dyadic h y x
symmetric h x y = reflexive (P.cong h (⊕-comm x y))

mul : ∀ {n} (h g : Bits n → Carrier) x y → (Dyadic h · Dyadic g) x y ≈ Dyadic (h ⋆ g) x y
mul {n} h g x y = begin
  Σ (λ z → h (x ⊕ z) * g (z ⊕ y))
    ≈⟨ Σ-translate {n} (λ z → h (x ⊕ z) * g (z ⊕ y)) x ⟨
  Σ (λ z → h (x ⊕ (z ⊕ x)) * g ((z ⊕ x) ⊕ y))
    ≈⟨ Σ-cong {n} (λ z → *-cong (reflexive (P.cong h (⊕-cancel-front x z))) (reflexive (P.cong g (right z)))) ⟩
  Σ (λ z → h z * g ((x ⊕ y) ⊕ z))  ∎
  where
  right : ∀ z → (z ⊕ x) ⊕ y P.≡ (x ⊕ y) ⊕ z
  right z = P.trans (P.cong (_⊕ y) (⊕-comm z x)) (P.trans (⊕-assoc x z y)
              (P.trans (P.cong (x ⊕_) (⊕-comm z y)) (P.sym (⊕-assoc x y z))))

convolution-comm : ∀ {n} (h g : Bits n → Carrier) w → (h ⋆ g) w ≈ (g ⋆ h) w
convolution-comm {n} h g w = begin
  Σ (λ z → h z * g (w ⊕ z))
    ≈⟨ Σ-translate {n} (λ z → h z * g (w ⊕ z)) w ⟨
  Σ (λ z → h (z ⊕ w) * g (w ⊕ (z ⊕ w)))
    ≈⟨ Σ-cong {n} (λ z → trans (*-comm _ _) (*-cong (reflexive (P.cong g (⊕-cancel-front w z))) (reflexive (P.cong h (⊕-comm z w))))) ⟩
  Σ (λ z → g z * h (w ⊕ z))  ∎

commute : ∀ {n} (h g : Bits n → Carrier) x y → (Dyadic h · Dyadic g) x y ≈ (Dyadic g · Dyadic h) x y
commute h g x y = trans (mul h g x y) (trans (convolution-comm h g (x ⊕ y)) (sym (mul g h x y)))

eigenvector : ∀ {n} (h : Bits n → Carrier) u x → Σ (λ y → Dyadic h x y * χ u y) ≈ W h u * χ u x
eigenvector {n} h u x = begin
  Σ (λ y → h (x ⊕ y) * χ u y)
    ≈⟨ Σ-translate {n} (λ y → h (x ⊕ y) * χ u y) x ⟨
  Σ (λ y → h (x ⊕ (y ⊕ x)) * χ u (y ⊕ x))
    ≈⟨ Σ-cong {n} (λ y → *-cong (reflexive (P.cong h (⊕-cancel-front x y))) (χ-⊕ u y x)) ⟩
  Σ (λ y → h y * (χ u y * χ u x))
    ≈⟨ Σ-cong {n} (λ y → trans (sym (*-assoc _ _ _)) (*-congʳ (*-comm _ _))) ⟩
  Σ (λ y → (χ u y * h y) * χ u x)
    ≈⟨ Σ-cong {n} (λ y → *-comm _ _) ⟩
  Σ (λ y → χ u x * (χ u y * h y))
    ≈⟨ Σ-*ˡ {n} _ _ ⟩
  χ u x * W h u
    ≈⟨ *-comm _ _ ⟩
  W h u * χ u x  ∎
