{-# OPTIONS --safe --without-K #-}
-- Unnormalized subgroup averages.
--
-- Let G carry an associative operation _∙_ and list a finite subgroup H as
-- h : Fin m → G, closed under the operation in the form: for each i,
-- j ↦ hᵢ ∙ hⱼ is a permutation of H (`Closed`). The subgroup sum
--   (P f)(x) = Σⱼ f(x ∙ hⱼ)
-- satisfies P(P f) = m·P f (`idempotent`), so P/m is a projection when m is
-- invertible. For a character χ (χ(x ∙ y) ≈ χ(x)χ(y)),
-- P χ = (Σⱼ χ(hⱼ))·χ (`character`): P χ = m·χ when χ is trivial on H
-- (`character-trivial`) and P χ = 0 when χ(hᵢ) − 1 is invertible for some
-- i (`character-nontrivial`, from `Fourier.CharacterSum.vanish`).
-- Provenance: the subgroup projection of the original RH proof
--   (`Deduction.ch_balance`, `Deduction.CharacterBalanceMoves.core`, as
--   described in the rh-lean-roadmap reading guide); constructive
--   unnormalized counterpart over a commutative ring, not a port.
open import Algebra.Bundles using (CommutativeRing)
module Fourier.SubgroupAverage {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-permute)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-replicate)
open import Algebra.Definitions.RawMonoid +-rawMonoid using (_×_)
open import Fourier.CharacterSum R using (vanish)

module _ {g} {G : Set g} (_∙_ : G → G → G) (assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z))
  {m} (h : Fin m → G) (π : Fin m → Permutation m m) (closed : ∀ i j → h (π i ⟨$⟩ʳ j) ≡ h i ∙ h j) where

  Av : (G → Carrier) → G → Carrier
  Av f x = sum (λ j → f (x ∙ h j))

  idempotent : ∀ f x → Av (Av f) x ≈ m × Av f x
  idempotent f x = begin
    sum (λ i → sum (λ j → f ((x ∙ h i) ∙ h j)))
      ≈⟨ sum-cong-≋ {m} (λ i → sum-cong-≋ {m} (λ j → reflexive (P.cong f (P.trans (assoc x (h i) (h j)) (P.cong (x ∙_) (P.sym (closed i j))))))) ⟩
    sum (λ i → sum (λ j → f (x ∙ h (π i ⟨$⟩ʳ j))))
      ≈⟨ sum-cong-≋ {m} (λ i → sym (sum-permute (λ j → f (x ∙ h j)) (π i))) ⟩
    sum {m} (λ _ → Av f x)
      ≈⟨ sum-replicate m ⟩
    m × Av f x ∎

  module _ (χ : G → Carrier) (hom : ∀ x y → χ (x ∙ y) ≈ χ x * χ y) where

    character : ∀ x → Av χ x ≈ sum (λ j → χ (h j)) * χ x
    character x = trans (sum-cong-≋ {m} (λ j → trans (hom x (h j)) (*-comm _ _))) (sym (*-distribʳ-sum (χ x) (λ j → χ (h j))))

    character-trivial : (∀ j → χ (h j) ≈ 1#) → ∀ x → Av χ x ≈ m × χ x
    character-trivial triv x = trans (sum-cong-≋ {m} (λ j → trans (hom x (h j)) (trans (*-congˡ (triv j)) (*-identityʳ _)))) (sum-replicate m)

    character-nontrivial : ∀ i u → u * (χ (h i) - 1#) ≈ 1# → ∀ x → Av χ x ≈ 0#
    character-nontrivial i u inv x = trans (character x)
      (trans (*-congʳ (vanish (λ j → χ (h j)) (π i) (χ (h i)) (λ j → trans (reflexive (P.cong χ (closed i j))) (hom (h i) (h j))) u inv)) (zeroˡ _))
