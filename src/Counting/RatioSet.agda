{-# OPTIONS --safe --without-K #-}
-- Size of a ratio set: (q − 1)·|R| ≤ (q^a − 1)(q^b − 1).
--
-- K is a field enumerated as Fin M. The nonzero elements of U and V are
-- enumerated as us : Fin A → K and vs : Fin B → K (A = q^a − 1 and
-- B = q^b − 1 for F-subspaces of dimensions a, b). A group of k scalars
-- cs : Fin k → K∖0 (the k = q − 1 units of F) acts on U∖0 and V∖0 by
-- multiplication (`scaleU`, `scaleV`). The ratio map
--   (i, j) ↦ us i / vs j
-- is constant on the orbits (c·u)/(c·v) = u/v, and the action on pairs is
-- free because c·v = c′·v with v ≠ 0 forces c = c′. So every ratio has a
-- whole orbit of k pairs in its fibre, and
--   k · |R| ≤ A · B                                      (`ratio-bound`),
-- by `Counting.FreeOrbits.image-bound`.
-- Source: ePrint 2026/2880, Section 5.1, Theorem 6.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Counting.RatioSet {Kc : Set}
  {_⊕_ _⊗_ : Kc → Kc → Kc} {⊖_ : Kc → Kc} {𝟘 𝟙 : Kc}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Data.Nat.Base using (ℕ; _*_; _≤_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Algebra.RatioSet isField inverse using (K; inv; inv-r; cancel)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing K using (1#; 0#) renaming (_*_ to _·_)
open import Ring.IntegerSolver K using (solve; _:=_; _:*_)
open import Counting.FreeOrbits using ([_]; in-image; image-bound)
open import Data.Bool.Base using (Bool)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)

module _ {M k A B : ℕ} (toK : Fin M → Kc) (fromK : Kc → Fin M)
  (cs : Fin k → Kc) (cs-injective : ∀ {g g′} → cs g ≡ cs g′ → g ≡ g′)
  (us : Fin A → Kc) (vs : Fin B → Kc) (vs-nonzero : ∀ j → vs j ≢ 0#)
  (scaleU : Fin k → Fin A → Fin A) (scaleU-correct : ∀ g i → us (scaleU g i) ≡ cs g · us i)
  (scaleV : Fin k → Fin B → Fin B) (scaleV-correct : ∀ g j → vs (scaleV g j) ≡ cs g · vs j) where

  private
    pair : Fin (A * B) → Fin A
    pair x = proj₁ (remQuot {A} B x)
    pair′ : Fin (A * B) → Fin B
    pair′ x = proj₂ (remQuot {A} B x)

  -- The ratio of a pair, as a point of Fin M.
  ratio : Fin (A * B) → Fin M
  ratio x = fromK (us (pair x) · inv (vs (pair′ x)) (vs-nonzero (pair′ x)))

  act : Fin k → Fin (A * B) → Fin (A * B)
  act g x = combine (scaleU g (pair x)) (scaleV g (pair′ x))

  private
    second : ∀ g x → pair′ (act g x) ≡ scaleV g (pair′ x)
    second g x = cong proj₂ (remQuot-combine (scaleU g (pair x)) (scaleV g (pair′ x)))

    first : ∀ g x → pair (act g x) ≡ scaleU g (pair x)
    first g x = cong proj₁ (remQuot-combine (scaleU g (pair x)) (scaleV g (pair′ x)))

    -- Any inverse y of c·v satisfies c·y = v⁻¹.
    scaled-inverse : ∀ c v (nv : v ≢ 0#) y → (c · v) · y ≡ 1# → c · y ≡ inv v nv
    scaled-inverse c v nv y e = cancel v nv (trans (solve 3 (λ c v y → v :* (c :* y) := (c :* v) :* y) refl c v y) (trans e (sym (inv-r v nv))))

  free : ∀ x {g g′} → act g x ≡ act g′ x → g ≡ g′
  free x {g} {g′} e = cs-injective (cancel v (vs-nonzero j) (trans (*-comm′ v (cs g)) (trans (sym (scaleV-correct g j))
    (trans (cong vs same) (trans (scaleV-correct g′ j) (*-comm′ (cs g′) v))))))
    where
    j = pair′ x
    v = vs j
    *-comm′ = CommutativeRing.*-comm K
    same : scaleV g j ≡ scaleV g′ j
    same = trans (sym (second g x)) (trans (cong pair′ e) (second g′ x))

  constant : ∀ g x → ratio (act g x) ≡ ratio x
  constant g x = cong fromK (begin
    us (pair (act g x)) · inv (vs (pair′ (act g x))) (vs-nonzero _)
      ≡⟨ cong₂ _·_ (trans (cong us (first g x)) (scaleU-correct g i)) refl ⟩
    (cs g · us i) · inv (vs (pair′ (act g x))) (vs-nonzero _)
      ≡⟨ solve 3 (λ c u y → (c :* u) :* y := u :* (c :* y)) refl (cs g) (us i) _ ⟩
    us i · (cs g · inv (vs (pair′ (act g x))) (vs-nonzero _))
      ≡⟨ cong (us i ·_) (scaled-inverse (cs g) (vs j) (vs-nonzero j) _ (trans (sym (moved)) (inv-r _ (vs-nonzero _)))) ⟩
    us i · inv (vs j) (vs-nonzero j) ∎)
    where
    open ≡-Reasoning
    i = pair x
    j = pair′ x
    moved : vs (pair′ (act g x)) · inv (vs (pair′ (act g x))) (vs-nonzero _) ≡ (cs g · vs j) · inv (vs (pair′ (act g x))) (vs-nonzero _)
    moved = cong (_· inv (vs (pair′ (act g x))) (vs-nonzero _)) (trans (cong vs (second g x)) (scaleV-correct g j))

  -- R as a decidable subset of Fin M.
  in-R : Fin M → Bool
  in-R = in-image act free ratio constant

  -- k · |R| ≤ A · B.
  ratio-bound : k * sum (λ y → [ in-R y ]) ≤ A * B
  ratio-bound = image-bound act free ratio constant
