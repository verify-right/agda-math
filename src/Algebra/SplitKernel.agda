{-# OPTIONS --safe --without-K #-}
-- Projection onto a split kernel.
--
-- Let L : V → W be a homomorphism of abelian groups with a homomorphic
-- section s (L ∘ s = id), and P(v) = v − s(L v). Then
--   V ≅ ker L × W,   v ↦ (P v, L v),   (k, w) ↦ k + s w      (`split`),
-- and for finite V, ker L, W (enumerations given) and any g,
--   Σ_{v ∈ V} g(P v) = |W| · Σ_{k ∈ ker L} g(k)             (`projection-sum`).
-- So a uniform v gives independent uniform P v ∈ ker L and L v ∈ W.
-- Equality on W is decidable, which makes kernel membership proofs unique.
-- Source: ePrint 2026/2880, Theorem 4 and Appendix D.5 (mask sampling).
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Bundles
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SplitKernel
  (𝕍 𝕎 : AbelianGroup 0ℓ 0ℓ)
  (V≡ : ∀ {x y} → AbelianGroup._≈_ 𝕍 x y → x ≡ y)
  (W≡ : ∀ {x y} → AbelianGroup._≈_ 𝕎 x y → x ≡ y)
  (_≟W_ : DecidableEquality (AbelianGroup.Carrier 𝕎)) where

module V = AbelianGroup 𝕍
module W = AbelianGroup 𝕎
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
import Probability.Finite
import Probability.SplitProjection

module _ (L : V.Carrier → W.Carrier) (L-+ : ∀ x y → L (x V.∙ y) ≡ L x W.∙ L y)
         (s : W.Carrier → V.Carrier) (s-+ : ∀ x y → s (x W.∙ y) ≡ s x V.∙ s y)
         (section : ∀ w → L (s w) ≡ w) where

  Ker : Set
  Ker = Σ V.Carrier (λ v → L v ≡ W.ε)

  project : V.Carrier → V.Carrier
  project v = v V.∙ V._⁻¹ (s (L v))

  private
    -- Homomorphisms preserve ε and inverses.
    L-ε : L V.ε ≡ W.ε
    L-ε = W≡ (W.trans (W.sym (W.identityʳ (L V.ε))) (W.trans (W.∙-congˡ (W.sym (W.inverseʳ (L V.ε))))
      (W.trans (W.sym (W.assoc _ _ _)) (W.trans (W.∙-congʳ (W.reflexive (P.trans (P.sym (L-+ V.ε V.ε)) (P.cong L (V≡ (V.identityˡ V.ε)))))) (W.inverseʳ (L V.ε))))))

    L-inv : ∀ x → L (V._⁻¹ x) ≡ W._⁻¹ (L x)
    L-inv x = W≡ (W.trans (W.sym (W.identityˡ (L (V._⁻¹ x)))) (W.trans (W.∙-congʳ (W.sym (W.inverseˡ (L x))))
      (W.trans (W.assoc _ _ _) (W.trans (W.∙-congˡ (W.reflexive (P.trans (P.sym (L-+ x (V._⁻¹ x))) (P.trans (P.cong L (V≡ (V.inverseʳ x))) L-ε)))) (W.identityʳ _)))))

  project-kernel : ∀ v → L (project v) ≡ W.ε
  project-kernel v = P.trans (L-+ v _) (P.trans (P.cong (L v W.∙_) (P.trans (L-inv (s (L v))) (P.cong W._⁻¹ (section (L v))))) (W≡ (W.inverseʳ (L v))))

  split : V.Carrier ↔ (Ker × W.Carrier)
  split = mk↔ₛ′ to from to-from from-to
    where
    to : V.Carrier → Ker × W.Carrier
    to v = (project v , project-kernel v) , L v
    from : Ker × W.Carrier → V.Carrier
    from ((k , _) , w) = k V.∙ s w
    from-to : ∀ v → from (to v) ≡ v
    from-to v = V≡ (V.trans (V.assoc _ _ _) (V.trans (V.∙-congˡ (V.inverseˡ (s (L v)))) (V.identityʳ v)))
    L-from : ∀ k w → L k ≡ W.ε → L (k V.∙ s w) ≡ w
    L-from k w e = P.trans (L-+ k (s w)) (P.trans (P.cong₂ W._∙_ e (section w)) (W≡ (W.identityˡ w)))
    to-from : ∀ x → to (from x) ≡ x
    to-from ((k , e) , w) = P.cong₂ _,_ kernel-part (L-from k w e)
      where
      value : project (k V.∙ s w) ≡ k
      value = P.trans (P.cong (λ t → (k V.∙ s w) V.∙ V._⁻¹ (s t)) (L-from k w e))
        (V≡ (V.trans (V.assoc _ _ _) (V.trans (V.∙-congˡ (V.inverseʳ (s w))) (V.identityʳ k))))
      kernel-part : (project (k V.∙ s w) , project-kernel (k V.∙ s w)) ≡ (k , e)
      kernel-part = pair value
        where
        pair : ∀ {a} → a ≡ k → ∀ {p q} → _≡_ {A = Ker} (a , p) (k , q)
        pair P.refl = P.cong (k ,_) (Decidable⇒UIP.≡-irrelevant _≟W_ _ _)

  -- The same law for finite setoid enumerations (`Probability.Finite`):
  -- `Probability.SplitProjection.projection-law`, whose `project` is this
  -- one. That version needs only λ(s a) ≈ a and setoid equality; here it
  -- is specialized to the hypotheses of this module.
  module Counting (FV : Probability.Finite.Finite V.setoid) (FW : Probability.Finite.Finite W.setoid) =
    Probability.SplitProjection 𝕍 FV 𝕎 FW L (λ e → W.reflexive (P.cong L (V≡ e))) (λ x y → W.reflexive (L-+ x y))
      s (λ e → V.reflexive (P.cong s (W≡ e))) (λ a → W.reflexive (section a))

  -- Summing a test of P v over V.
  module Sums {c ℓ} (R : Algebra.Bundles.CommutativeSemiring c ℓ) where
    open Algebra.Bundles.CommutativeSemiring R using (Carrier; _≈_; refl; sym; trans; reflexive; setoid; +-commutativeMonoid; semiring)
    open import Data.Nat.Base as ℕ using (ℕ)
    open import Data.Fin.Base using (Fin; combine; remQuot)
    open import Data.Fin.Properties using (*↔×; remQuot-combine)
    open import Data.Fin.Permutation using (_⟨$⟩ʳ_)
    open import Function.Bundles using (Inverse)
    open import Function.Properties.Inverse using (↔-trans; ↔-sym)
    open import Data.Product.Function.NonDependent.Propositional using (_×-↔_)
    open import Algebra.Properties.Semiring.Sum semiring using (sum)
    import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
    open import Counting.WeightedFinite +-commutativeMonoid using (sum-combine)

    projection-sum : ∀ {a k b} (eV : Fin a ↔ V.Carrier) (eK : Fin k ↔ Ker) (eW : Fin b ↔ W.Carrier) (g : V.Carrier → Carrier) →
      sum (λ i → g (project (Inverse.to eV i))) ≈ sum {b} (λ _ → sum (λ j → g (proj₁ (Inverse.to eK j))))
    projection-sum {a} {k} {b} eV eK eW g =
      trans (CM.sum-permute f π)
        (trans (sum-combine k b (λ x → f (π ⟨$⟩ʳ x)))
          (trans (CM.sum-cong-≋ {k} {λ c → sum (λ d → f (π ⟨$⟩ʳ combine c d))} {λ c → sum {b} (λ _ → h c)}
                   (λ c → CM.sum-cong-≋ {b} {λ d → f (π ⟨$⟩ʳ combine c d)} {λ _ → h c} (λ d → reflexive (value c d))))
            (CM.∑-comm {k} {b} (λ c _ → h c))))
      where
      f = λ i → g (project (Inverse.to eV i))
      h = λ c → g (proj₁ (Inverse.to eK c))
      π : Fin (k ℕ.* b) ↔ Fin a
      π = ↔-trans *↔× (↔-trans (eK ×-↔ eW) (↔-trans (↔-sym split) (↔-sym eV)))
      value : ∀ c d → f (π ⟨$⟩ʳ combine c d) ≡ h c
      value c d = P.cong g (P.trans (P.cong project (Inverse.strictlyInverseˡ eV _))
        (P.trans (P.cong (λ x → proj₁ (proj₁ (Inverse.to split (Inverse.from split (Inverse.to eK (proj₁ x) , Inverse.to eW (proj₂ x)))))) (remQuot-combine c d))
          (P.cong (λ x → proj₁ (proj₁ x)) (Inverse.strictlyInverseˡ split (Inverse.to eK c , Inverse.to eW d)))))
