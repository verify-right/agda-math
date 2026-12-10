{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃ with B = (1, 2)ᵀ and X uniform on 𝔽₃: the views (0,0) + B·X and
-- (1,2) + B·X = (0,0) + B·(1 + X) have the same law; e.g. each hits (0, 0)
-- for exactly one X.
module LinearAlgebra.AffineViewExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
import Data.Fin.Properties
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Nullary.Decidable using (from-yes; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable
open import Counting.Finite using (count; vectors)

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open import LinearAlgebra.AffineView (CommutativeRing.isCommutativeRing 𝔽₃)

B : Fin 2 → Fin 1 → Fin 3
B 0F _ = 1F
B 1F _ = 2F

zero-view : (v : Vec (Fin 3) 2) → Dec (v ≡ 0F ∷ 0F ∷ [])
zero-view v = ≡-dec Data.Fin.Properties._≟_ v (0F ∷ 0F ∷ [])

hits : count (vectors 3 1) (λ x → zero-view (view (λ _ → 0F) B x)) ≡ 1
hits = refl

same : _ ≡ _
same = same-law B (λ _ → 0F) (λ _ → 1F) zero-view

shifted-hits : count (vectors 3 1) (λ x → zero-view (view (λ i → B i 0F) B x)) ≡ 1
shifted-hits = refl

-- The point B·1 = (1, 2) has as many preimages as 0 (one each).
fibre : _ ≡ _
fibre = fibre-size B (λ _ → 1F) zero-view

-- Conversely, equal laws of the views with offsets 0 and B·1 recover the
-- translation x = 1.
open import Data.Product.Base using (proj₁)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid 𝔽₃) using (sum)
open import Data.Vec.Base using ([]; _∷_)

recovered : proj₁ (converse B (λ _ → 0F) (λ i → CommutativeRing._+_ 𝔽₃ 0F (sum (λ j → CommutativeRing._*_ 𝔽₃ (B i j) 1F))) (λ T? → same-law B (λ _ → 0F) (λ _ → 1F) T?)) ≡ 1F ∷ []
recovered = refl
