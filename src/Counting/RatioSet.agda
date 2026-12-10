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
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Unary
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Algebra.RatioSet isField inverse using (K; inv; inv-r; cancel)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing K using (1#; 0#) renaming (_*_ to _·_)
open import Ring.IntegerSolver K using (solve; _:=_; _:*_)
open import Counting.FreeOrbits using ([_]; in-image; image-bound)
open import Data.Bool.Base using (Bool; true)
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

  ----------------------------------------------------------------------
  -- Values r ∉ {1} with a nonzero point in (1 − r)U ∩ rV number at most |R|.
  --
  -- If us, vs enumerate U∖0 and V∖0 and Fin M ↔ K, the map r ↦ ρ(r)
  -- sends such r into R (`Algebra.RatioSet.meet⇔ratio`) injectively
  -- (`ρ-injective`), so `Counting.SubsetInjection` bounds their number.
  -- With the two values r ∈ {0, 1} added, the probability that a uniform
  -- r ∈ K is bad is at most (|R| + 2)/|K|.
  module Bad {p} (U V : Relation.Unary.Pred Kc p)
    (toK-fromK : ∀ x → toK (fromK x) ≡ x) (fromK-toK : ∀ y → fromK (toK y) ≡ y)
    (indexU : ∀ u → U u → u ≢ 0# → Σ (Fin A) λ i → us i ≡ u)
    (indexV : ∀ v → V v → v ≢ 0# → Σ (Fin B) λ j → vs j ≡ v) where
    open import Algebra.RatioSet isField inverse using (ρ; ρ-injective; Meets; InR; meet⇔ratio)
    open import Counting.SubsetInjection using (subset-injection)
    open CommutativeRing K using (_-_; *-comm; *-assoc; *-identityʳ)
    open import Data.Fin.Properties using () renaming (_≟_ to _≟F_)
    open import Relation.Nullary using (Dec; yes; no; does)
    open import Data.Empty using (⊥-elim)

    private
      _≟K_ : ∀ (x y : Kc) → Dec (x ≡ y)
      x ≟K y with fromK x ≟F fromK y
      ... | yes e = yes (trans (sym (toK-fromK x)) (trans (cong toK e) (toK-fromK y)))
      ... | no ne = no (λ e → ne (cong fromK e))

      image : ∀ r → Dec (1# - r ≡ 0#) → Fin M
      image r (yes _) = fromK r
      image r (no nr) = fromK (ρ r nr)

    h : Fin M → Fin M
    h y = image (toK y) ((1# - toK y) ≟K 0#)

    -- A decidable set P of values with 1 − r ≠ 0 and a nonzero meet.
    bad-bound : (P : Fin M → Bool) → (∀ y → P y ≡ true → (1# - toK y ≢ 0#) × Meets U V (toK y)) →
      sum (λ y → [ P y ]) ≤ sum (λ y → [ in-R y ])
    bad-bound P good = subset-injection P in-R h into inj
      where
      into : ∀ y → P y ≡ true → in-R (h y) ≡ true
      into y py with (1# - toK y) ≟K 0# | good y py
      ... | yes z | (nr , _) = ⊥-elim (nr z)
      ... | no nr | (_ , meets) with proj₁ (meet⇔ratio U V (toK y) nr) meets
      ... | (u , v , Uu , Vv , nu , nv , e) with indexU u Uu nu | indexV v Vv nv
      ... | (i , refl) | (j , refl) = hit (any? (λ x → ratio x ≟F fromK (ρ (toK y) nr)))
        where
        open import Data.Fin.Properties using (any?)
        x = combine i j
        same : ratio x ≡ fromK (ρ (toK y) nr)
        same = cong fromK (begin
          us (pair x) · inv (vs (pair′ x)) (vs-nonzero (pair′ x))
            ≡⟨ cong₂ (λ a b → us a · inv (vs b) (vs-nonzero b)) (cong proj₁ (remQuot-combine i j)) (cong proj₂ (remQuot-combine i j)) ⟩
          us i · inv (vs j) (vs-nonzero j)          ≡⟨ cong (_· inv (vs j) (vs-nonzero j)) (sym e) ⟩
          (ρ (toK y) nr · vs j) · inv (vs j) (vs-nonzero j) ≡⟨ *-assoc _ _ _ ⟩
          ρ (toK y) nr · (vs j · inv (vs j) (vs-nonzero j)) ≡⟨ cong (ρ (toK y) nr ·_) (inv-r (vs j) (vs-nonzero j)) ⟩
          ρ (toK y) nr · 1#                          ≡⟨ *-identityʳ _ ⟩
          ρ (toK y) nr ∎)
          where open ≡-Reasoning
        hit : (d : Dec (Σ (Fin (A * B)) λ x′ → ratio x′ ≡ fromK (ρ (toK y) nr))) → does d ≡ true
        hit (yes _) = refl
        hit (no none) = ⊥-elim (none (x , same))
      inj : ∀ y y′ → P y ≡ true → P y′ ≡ true → h y ≡ h y′ → y ≡ y′
      inj y y′ py py′ e with (1# - toK y) ≟K 0# | (1# - toK y′) ≟K 0# | good y py | good y′ py′
      ... | yes z | _ | (nr , _) | _ = ⊥-elim (nr z)
      ... | no _ | yes z | _ | (nr , _) = ⊥-elim (nr z)
      ... | no nr | no nr′ | _ | _ = trans (sym (fromK-toK y)) (trans (cong fromK
          (ρ-injective (toK y) (toK y′) nr nr′ (trans (sym (toK-fromK _)) (trans (cong toK e) (toK-fromK _))))) (fromK-toK y′))
