{-# OPTIONS --safe --without-K #-}
-- Coordinates in a tower of ring extensions.
--
-- For a ring homomorphism ι : R → S, a basis of S over R with n elements
-- (`Basis`) is a family v : Fin n → S with a coordinate map
-- c : S → Rⁿ such that
--   x = Σᵢ ι(c x i)·vᵢ                         (`expand`),
--   c (Σⱼ ι(uⱼ)·vⱼ) i = uᵢ                       (`unique`).
-- For a tower F → I → K with a basis e of I over F (a elements) and a
-- basis f of K over I (b elements), the products e_i·f_j form a basis of
-- K over F indexed by Fin a × Fin b (`Product`): the coordinates are
-- (i, j) ↦ c_I (c_K x j) i, and both laws follow by composing the laws of
-- the two bases. Hence [K : F] = [K : I]·[I : F] as index counts. Fields
-- are not needed: the argument uses only commutative rings and ring
-- homomorphisms.
-- Source: S. Lang, Algebra, 3rd ed., Chapter V, Proposition 1.2 (tower law);
--   ePrint 2026/2880, Section 5.2 (packing coordinates in field towers).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.Tower where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Level using (_⊔_)
open import Algebra.Morphism.Structures using (module RingMorphisms)
open import Algebra.Properties.CommutativeMonoid.Sum using (sum)

module _ {r ℓr s ℓs} (R : CommutativeRing r ℓr) (S : CommutativeRing s ℓs) where
  private
    module R = CommutativeRing R
    module S = CommutativeRing S

  -- A basis of S over R along ι.
  record Basis (ι : R.Carrier → S.Carrier) (n : ℕ) : Set (r ⊔ ℓr ⊔ s ⊔ ℓs) where
    field
      vec : Fin n → S.Carrier
      coord : S.Carrier → Fin n → R.Carrier
      coord-cong : ∀ {x y} → x S.≈ y → ∀ i → coord x i R.≈ coord y i
      expand : ∀ x → sum S.+-commutativeMonoid (λ i → ι (coord x i) S.* vec i) S.≈ x
      unique : ∀ (u : Fin n → R.Carrier) i → coord (sum S.+-commutativeMonoid (λ j → ι (u j) S.* vec j)) i R.≈ u i

    -- The inverse of the coordinate map.
    combine : (Fin n → R.Carrier) → S.Carrier
    combine u = sum S.+-commutativeMonoid (λ j → ι (u j) S.* vec j)

-- A ring homomorphism maps finite sums to finite sums.
module _ {r ℓr s ℓs} {R : CommutativeRing r ℓr} {S : CommutativeRing s ℓs} {ι : CommutativeRing.Carrier R → CommutativeRing.Carrier S}
  (hom : RingMorphisms.IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) ι) where
  private
    module R = CommutativeRing R
    module S = CommutativeRing S
  open RingMorphisms.IsRingHomomorphism hom

  hom-sum : ∀ {n} (f : Fin n → R.Carrier) → ι (sum R.+-commutativeMonoid f) S.≈ sum S.+-commutativeMonoid (λ i → ι (f i))
  hom-sum {zero} f = 0#-homo
  hom-sum {suc n} f = S.trans (+-homo (f Fin.zero) _) (S.+-congˡ (hom-sum (λ i → f (Fin.suc i))))

module Product {f ℓf i ℓi k ℓk} {F : CommutativeRing f ℓf} {I : CommutativeRing i ℓi} {K : CommutativeRing k ℓk}
  {ιFI : CommutativeRing.Carrier F → CommutativeRing.Carrier I} {ιIK : CommutativeRing.Carrier I → CommutativeRing.Carrier K}
  (homIK : RingMorphisms.IsRingHomomorphism (CommutativeRing.rawRing I) (CommutativeRing.rawRing K) ιIK)
  {a b : ℕ} (BI : Basis F I ιFI a) (BK : Basis I K ιIK b) where
  private
    module F = CommutativeRing F
    module I = CommutativeRing I
    module K = CommutativeRing K
    module BI = Basis BI
    module BK = Basis BK
    ΣI = sum I.+-commutativeMonoid
    ΣK = sum K.+-commutativeMonoid
  open RingMorphisms.IsRingHomomorphism homIK using (*-homo; ⟦⟧-cong)
  open import Relation.Binary.Reasoning.Setoid K.setoid
  open import Algebra.Properties.CommutativeMonoid.Sum K.+-commutativeMonoid using (sum-cong-≋)
  open import Algebra.Properties.Semiring.Sum K.semiring using (*-distribʳ-sum)

  ι : F.Carrier → K.Carrier
  ι x = ιIK (ιFI x)

  -- The product basis e_i·f_j.
  vec : Fin a → Fin b → K.Carrier
  vec i j = ιIK (BI.vec i) K.* BK.vec j

  coord : K.Carrier → Fin a → Fin b → F.Carrier
  coord x i j = BI.coord (BK.coord x j) i

  combine : (Fin a → Fin b → F.Carrier) → K.Carrier
  combine u = ΣK (λ j → ΣK (λ i → ι (u i j) K.* vec i j))

  private
    -- Σᵢ ι(u i j)·e_i f_j = ι_IK(Σᵢ ι_FI(u i j)·e_i)·f_j.
    column : ∀ (u : Fin a → Fin b → F.Carrier) j → ΣK (λ i → ι (u i j) K.* vec i j) K.≈ ιIK (BI.combine (λ i → u i j)) K.* BK.vec j
    column u j = begin
      ΣK (λ i → ι (u i j) K.* (ιIK (BI.vec i) K.* BK.vec j))
        ≈⟨ sum-cong-≋ {a} (λ i → K.trans (K.sym (K.*-assoc _ _ _)) (K.*-congʳ (K.sym (*-homo _ _)))) ⟩
      ΣK (λ i → ιIK (ιFI (u i j) I.* BI.vec i) K.* BK.vec j)
        ≈⟨ K.sym (*-distribʳ-sum {a} (BK.vec j) _) ⟩
      ΣK (λ i → ιIK (ιFI (u i j) I.* BI.vec i)) K.* BK.vec j
        ≈⟨ K.*-congʳ (K.sym (hom-sum {R = I} {S = K} homIK {a} (λ i → ιFI (u i j) I.* BI.vec i))) ⟩
      ιIK (BI.combine (λ i → u i j)) K.* BK.vec j ∎

    -- combine u = Σⱼ ι_IK(Σᵢ ι_FI(u i j)·e_i)·f_j.
    split : ∀ u → combine u K.≈ BK.combine (λ j → BI.combine (λ i → u i j))
    split u = sum-cong-≋ {b} (column u)

  expand : ∀ x → combine (coord x) K.≈ x
  expand x = begin
    combine (coord x)                                            ≈⟨ split (coord x) ⟩
    ΣK (λ j → ιIK (BI.combine (λ i → coord x i j)) K.* BK.vec j)  ≈⟨ sum-cong-≋ {b} (λ j → K.*-congʳ (⟦⟧-cong (BI.expand (BK.coord x j)))) ⟩
    ΣK (λ j → ιIK (BK.coord x j) K.* BK.vec j)                    ≈⟨ BK.expand x ⟩
    x ∎

  unique : ∀ u i j → coord (combine u) i j F.≈ u i j
  unique u i j = F.trans (BI.coord-cong (I.trans (BK.coord-cong (split u) j) (BK.unique _ j)) i) (BI.unique (λ i′ → u i′ j) i)
