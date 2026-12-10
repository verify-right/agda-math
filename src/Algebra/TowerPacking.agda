{-# OPTIONS --safe --without-K #-}
-- Packing commutes with multilinear evaluation.
--
-- Let e be a basis of I over F along ι : F → I (`Algebra.Tower.Basis`)
-- and W₀, …, W_{a−1} tables on {0,1}^ℓ with entries in F. Packing the
-- rows gives the I-valued table pack(W)(s) = Σ_j ι(W_j s)·e_j. Then
--   MLE(pack W)(ι r) = Σ_j ι(MLE(W_j)(r))·e_j    for r ∈ F^ℓ  (`pack-mle`),
-- because MLE is linear in the table (`mle-sum`) and ring homomorphisms
-- commute with MLE (`mle-hom`). Over a larger ring K ⊇ I (κ : I → K) and
-- any r ∈ K^ℓ,
--   MLE(κ ∘ pack W)(r) = Σ_j κ(e_j)·MLE(κ ∘ ι ∘ W_j)(r)    (`pack-mle-over`).
-- Source: ePrint 2026/2880, Section 5.2, Theorem 7 and Figs. 11–12;
--   multilinear extensions: Thaler, Proofs, Arguments, and Zero-Knowledge,
--   Lemma 3.8.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.TowerPacking where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Algebra.Morphism.Structures using (module RingMorphisms)
open import Algebra.Properties.CommutativeMonoid.Sum using (sum)
open import Algebra.Tower using (Basis; hom-sum)
import Polynomial.Multilinear as Multilinear

-- MLE is linear in the table: MLE(Σ_j c_j·T_j) = Σ_j c_j·MLE(T_j).
module _ {c ℓ} (S : CommutativeRing c ℓ) where
  open CommutativeRing S
  open Multilinear S using (Table; mle; mle-+; mle-scale; mle-zero; mle-cong)

  mle-sum : ∀ {a ℓ′} (cs : Fin a → Carrier) (T : Fin a → Table ℓ′) rs →
    mle (λ s → sum +-commutativeMonoid (λ j → cs j * T j s)) rs ≈ sum +-commutativeMonoid (λ j → cs j * mle (T j) rs)
  mle-sum {zero} cs T rs = mle-zero rs
  mle-sum {suc a} cs T rs = trans (mle-+ _ _ rs)
    (+-cong (mle-scale (cs Fin.zero) (T Fin.zero) rs) (mle-sum (λ j → cs (Fin.suc j)) (λ j → T (Fin.suc j)) rs))

-- Ring homomorphisms commute with MLE.
module _ {r ℓr s ℓs} {R : CommutativeRing r ℓr} {S : CommutativeRing s ℓs} {ι : CommutativeRing.Carrier R → CommutativeRing.Carrier S}
  (hom : RingMorphisms.IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) ι) where
  private
    module R = CommutativeRing R
    module S = CommutativeRing S
    module MR = Multilinear R
    module MS = Multilinear S
  open RingMorphisms.IsRingHomomorphism hom

  mle-hom : ∀ {n} (w : MR.Table n) rs → ι (MR.mle w rs) S.≈ MS.mle (λ b → ι (w b)) (map ι rs)
  mle-hom w [] = S.refl
  mle-hom w (x ∷ rs) = S.trans (+-homo _ _) (S.+-cong
    (S.trans (*-homo _ _) (S.*-cong (S.trans (+-homo _ _) (S.+-cong 1#-homo (-‿homo x))) (mle-hom _ rs)))
    (S.trans (*-homo _ _) (S.*-cong S.refl (mle-hom _ rs))))

module _ {f ℓf i ℓi} {F : CommutativeRing f ℓf} {I : CommutativeRing i ℓi} {ι : CommutativeRing.Carrier F → CommutativeRing.Carrier I}
  (hom : RingMorphisms.IsRingHomomorphism (CommutativeRing.rawRing F) (CommutativeRing.rawRing I) ι)
  {a : ℕ} (B : Basis F I ι a) where
  private
    module F = CommutativeRing F
    module I = CommutativeRing I
    module MF = Multilinear F
    module MI = Multilinear I
    module B = Basis B
  open import Algebra.Properties.CommutativeMonoid.Sum I.+-commutativeMonoid using (sum-cong-≋)

  -- The packed table s ↦ Σ_j ι(W_j s)·e_j.
  pack : ∀ {ℓ′} → (Fin a → MF.Table ℓ′) → MI.Table ℓ′
  pack W s = B.combine (λ j → W j s)

  pack-mle : ∀ {ℓ′} (W : Fin a → MF.Table ℓ′) (rs : Vec F.Carrier ℓ′) →
    MI.mle (pack W) (map ι rs) I.≈ sum I.+-commutativeMonoid (λ j → ι (MF.mle (W j) rs) I.* B.vec j)
  pack-mle W rs = I.trans (MI.mle-cong (λ s → sum-cong-≋ {a} (λ j → I.*-comm _ _)) (map ι rs))
    (I.trans (mle-sum I B.vec (λ j s → ι (W j s)) (map ι rs))
      (sum-cong-≋ {a} (λ j → I.trans (I.*-comm _ _) (I.*-congʳ (I.sym (mle-hom hom (W j) rs))))))

  -- Over a larger ring K ⊇ I, at any point r ∈ K^ℓ.
  module Over {k ℓk} {K : CommutativeRing k ℓk} {κ : I.Carrier → CommutativeRing.Carrier K}
    (homK : RingMorphisms.IsRingHomomorphism (CommutativeRing.rawRing I) (CommutativeRing.rawRing K) κ) where
    private
      module K = CommutativeRing K
      module MK = Multilinear K
    open RingMorphisms.IsRingHomomorphism homK using (*-homo)
    open import Algebra.Properties.CommutativeMonoid.Sum K.+-commutativeMonoid using () renaming (sum-cong-≋ to sum-cong-K)

    pack-mle-over : ∀ {ℓ′} (W : Fin a → MF.Table ℓ′) (rs : Vec K.Carrier ℓ′) →
      MK.mle (λ s → κ (pack W s)) rs K.≈ sum K.+-commutativeMonoid (λ j → κ (B.vec j) K.* MK.mle (λ s → κ (ι (W j s))) rs)
    pack-mle-over W rs = K.trans (MK.mle-cong (λ s → K.trans (hom-sum {R = I} {S = K} homK {a} _)
        (sum-cong-K {a} (λ j → K.trans (*-homo _ _) (K.*-comm _ _)))) rs)
      (mle-sum K (λ j → κ (B.vec j)) (λ j s → κ (ι (W j s))) rs)
