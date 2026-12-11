{-# OPTIONS --safe --without-K #-}
-- Vectors over an abelian group form an abelian group under pointwise
-- operations and pointwise equality: the n-fold direct product Gⁿ.
-- Standard construction; `Algebra.Construct.Pointwise` in the standard
-- library gives the same structure on functions A → G.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.VecGroup {a ℓ} (G : AbelianGroup a ℓ) where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; map; replicate)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
open import Algebra.Structures using (IsAbelianGroup)

open AbelianGroup G

vecGroup : ℕ → AbelianGroup a (a ⊔ ℓ)
vecGroup n = record
  { Carrier = Vec Carrier n
  ; _≈_ = Pointwise _≈_
  ; _∙_ = zipWith _∙_
  ; ε = replicate n ε
  ; _⁻¹ = map _⁻¹
  ; isAbelianGroup = laws
  }
  where
  ≋ = Pointwise _≈_

  cong₂ : ∀ {m} {x y u v : Vec Carrier m} → ≋ x y → ≋ u v → ≋ (zipWith _∙_ x u) (zipWith _∙_ y v)
  cong₂ [] [] = []
  cong₂ (e ∷ es) (f ∷ fs) = ∙-cong e f ∷ cong₂ es fs

  assoc′ : ∀ {m} (x y z : Vec Carrier m) → ≋ (zipWith _∙_ (zipWith _∙_ x y) z) (zipWith _∙_ x (zipWith _∙_ y z))
  assoc′ [] [] [] = []
  assoc′ (x ∷ xs) (y ∷ ys) (z ∷ zs) = assoc x y z ∷ assoc′ xs ys zs

  idˡ : ∀ {m} (x : Vec Carrier m) → ≋ (zipWith _∙_ (replicate m ε) x) x
  idˡ [] = []
  idˡ (x ∷ xs) = identityˡ x ∷ idˡ xs

  idʳ : ∀ {m} (x : Vec Carrier m) → ≋ (zipWith _∙_ x (replicate m ε)) x
  idʳ [] = []
  idʳ (x ∷ xs) = identityʳ x ∷ idʳ xs

  invˡ : ∀ {m} (x : Vec Carrier m) → ≋ (zipWith _∙_ (map _⁻¹ x) x) (replicate m ε)
  invˡ [] = []
  invˡ (x ∷ xs) = inverseˡ x ∷ invˡ xs

  invʳ : ∀ {m} (x : Vec Carrier m) → ≋ (zipWith _∙_ x (map _⁻¹ x)) (replicate m ε)
  invʳ [] = []
  invʳ (x ∷ xs) = inverseʳ x ∷ invʳ xs

  inv-cong : ∀ {m} {x y : Vec Carrier m} → ≋ x y → ≋ (map _⁻¹ x) (map _⁻¹ y)
  inv-cong [] = []
  inv-cong (e ∷ es) = ⁻¹-cong e ∷ inv-cong es

  comm′ : ∀ {m} (x y : Vec Carrier m) → ≋ (zipWith _∙_ x y) (zipWith _∙_ y x)
  comm′ [] [] = []
  comm′ (x ∷ xs) (y ∷ ys) = comm x y ∷ comm′ xs ys

  laws : IsAbelianGroup (Pointwise _≈_) (zipWith _∙_) (replicate n ε) (map _⁻¹)
  laws = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = PW.isEquivalence isEquivalence n ; ∙-cong = cong₂ }
          ; assoc = assoc′ }
        ; identity = idˡ , idʳ }
      ; inverse = invˡ , invʳ
      ; ⁻¹-cong = inv-cong }
    ; comm = comm′ }
