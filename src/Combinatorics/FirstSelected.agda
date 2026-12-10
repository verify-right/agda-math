{-# OPTIONS --safe --without-K #-}
-- The first-selected-index recurrence.
--
-- Blocks 0, 1, 2, … carry weights V j (block not selected), W j (block
-- selected, and it is the first selected block) and L j (selected, not
-- the first), in a commutative semiring (for instance polynomials in z,
-- the weight enumerators of the blocks). A selection pattern S on t
-- blocks has weight
--   wt S = ∏_j (V j, W j or L j according to S),
-- and is admissible when its first selected index is below k, or, if it
-- selects nothing, when t < k (`firstOr 0 S t < k`).
-- The recurrence
--   D 0 f = [f = 0][0 < k],
--   D (t+1) 0 = [t+1 < k]·V t·D t 0,
--   D (t+1) (f+1) = V t·D t (f+1) + (W t if f = 0, else L t)·D t f
-- sums wt S over the admissible patterns with exactly f selected blocks
-- (`recurrence`). The transition into f = 1 at t + 1 = k uses D t 0 before
-- the zero-selected state is discarded; k = 0 makes everything zero.
-- Patterns are summed by appending the last block (`Σˢ`).
-- Source: shell counting for the HQC Model 2 reference decoder (fixed-
--   profile product of the V, L and W block kernels); elementary.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
module Combinatorics.FirstSelected {c ℓ} (R : CommutativeSemiring c ℓ)
  (V W L : ℕ → CommutativeSemiring.Carrier R) (k : ℕ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (zero; suc; _<ᵇ_; _≡ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_; not)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.NaturalSolver R using (solve; _:=_; _:+_; _:*_; con)

-- [b] in R.
ind : Bool → Carrier
ind true = 1#
ind false = 0#

------------------------------------------------------------------------
-- Patterns.

-- The factor of block j, given whether a block was selected before it.
term : ℕ → Bool → Bool → Carrier
term j seen false = V j
term j false true = W j
term j true true = L j

-- wt from block j on, after `seen`.
wt : ∀ {t} → ℕ → Bool → Vec Bool t → Carrier
wt j s [] = 1#
wt j s (b ∷ S) = term j s b * wt (suc j) (s ∨ b) S

count : ∀ {t} → Vec Bool t → ℕ
count [] = 0
count (true ∷ S) = suc (count S)
count (false ∷ S) = count S

-- Index of the first selected block (offset j), or the default d.
firstOr : ∀ {t} → ℕ → Vec Bool t → ℕ → ℕ
firstOr j [] d = d
firstOr j (true ∷ S) d = j
firstOr j (false ∷ S) d = firstOr (suc j) S d

any : ∀ {t} → Vec Bool t → Bool
any S = 0 <ᵇ count S

-- Sum over all patterns on t blocks, appending the last block.
Σˢ : ∀ t → (Vec Bool t → Carrier) → Carrier
Σˢ zero G = G []
Σˢ (suc t) G = Σˢ t (λ S → G (S ∷ʳ false) + G (S ∷ʳ true))

-- Admissible patterns with f selected blocks.
P : ℕ → ℕ → Carrier
P t f = Σˢ t (λ S → ind ((count S ≡ᵇ f) ∧ (firstOr 0 S t <ᵇ k)) * wt 0 false S)

D : ℕ → ℕ → Carrier
D zero f = ind ((f ≡ᵇ 0) ∧ (0 <ᵇ k))
D (suc t) zero = ind (suc t <ᵇ k) * (V t * D t zero)
D (suc t) (suc f) = V t * D t (suc f) + (if f ≡ᵇ 0 then W t else L t) * D t f

------------------------------------------------------------------------
-- Appending a block.

private
  ∨-false : ∀ s → s ∨ false ≡ s
  ∨-false true = P.refl
  ∨-false false = P.refl

  seen-cons : ∀ {t} s c (S : Vec Bool t) → (s ∨ c) ∨ any S ≡ s ∨ any (c ∷ S)
  seen-cons true c S = P.refl
  seen-cons false true S = P.refl
  seen-cons false false S = P.refl

  T-true : ∀ {b} → b ≡ true → Data.Bool.Base.T b
  T-true P.refl = _

  import Data.Bool.Base

wt-snoc : ∀ {t} j s (S : Vec Bool t) b → wt j s (S ∷ʳ b) ≈ wt j s S * term (j ℕ.+ t) (s ∨ any S) b
wt-snoc j s [] b = trans (*-identityʳ _) (trans (reflexive (P.cong₂ (λ u v → term u v b) (P.sym (ℕP.+-identityʳ j)) (P.sym (∨-false s))))
  (sym (*-identityˡ _)))
wt-snoc {suc t} j s (c ∷ S) b = begin
  term j s c * wt (suc j) (s ∨ c) (S ∷ʳ b)
    ≈⟨ *-congˡ (wt-snoc (suc j) (s ∨ c) S b) ⟩
  term j s c * (wt (suc j) (s ∨ c) S * term (suc j ℕ.+ t) ((s ∨ c) ∨ any S) b)
    ≈⟨ sym (*-assoc _ _ _) ⟩
  (term j s c * wt (suc j) (s ∨ c) S) * term (suc j ℕ.+ t) ((s ∨ c) ∨ any S) b
    ≈⟨ *-congˡ (reflexive (P.cong₂ (λ u v → term u v b) (P.sym (ℕP.+-suc j t)) (seen-cons s c S))) ⟩
  (term j s c * wt (suc j) (s ∨ c) S) * term (j ℕ.+ suc t) (s ∨ any (c ∷ S)) b ∎

count-false : ∀ {t} (S : Vec Bool t) → count (S ∷ʳ false) ≡ count S
count-false [] = P.refl
count-false (true ∷ S) = P.cong suc (count-false S)
count-false (false ∷ S) = count-false S

count-true : ∀ {t} (S : Vec Bool t) → count (S ∷ʳ true) ≡ suc (count S)
count-true [] = P.refl
count-true (true ∷ S) = P.cong suc (count-true S)
count-true (false ∷ S) = count-true S

firstOr-false : ∀ {t} j (S : Vec Bool t) d → firstOr j (S ∷ʳ false) d ≡ firstOr j S d
firstOr-false j [] d = P.refl
firstOr-false j (true ∷ S) d = P.refl
firstOr-false j (false ∷ S) d = firstOr-false (suc j) S d

firstOr-true : ∀ {t} j (S : Vec Bool t) d → firstOr j (S ∷ʳ true) d ≡ firstOr j S (j ℕ.+ t)
firstOr-true j [] d = P.sym (ℕP.+-identityʳ j)
firstOr-true j (true ∷ S) d = P.refl
firstOr-true {suc t} j (false ∷ S) d = P.trans (firstOr-true (suc j) S d) (P.cong (firstOr (suc j) S) (P.sym (ℕP.+-suc j t)))

-- Without selected blocks the default is returned; with one, it is ignored.
firstOr-none : ∀ {t} j (S : Vec Bool t) d → count S ≡ 0 → firstOr j S d ≡ d
firstOr-none j [] d _ = P.refl
firstOr-none j (false ∷ S) d e = firstOr-none (suc j) S d e

firstOr-some : ∀ {t} j (S : Vec Bool t) d d′ → count S ≢ 0 → firstOr j S d ≡ firstOr j S d′
firstOr-some j [] d d′ ne = Data.Empty.⊥-elim (ne P.refl)
  where import Data.Empty
firstOr-some j (true ∷ S) d d′ _ = P.refl
firstOr-some j (false ∷ S) d d′ ne = firstOr-some (suc j) S d d′ ne

------------------------------------------------------------------------
-- Sums over patterns.

Σˢ-cong : ∀ t {G H : Vec Bool t → Carrier} → (∀ S → G S ≈ H S) → Σˢ t G ≈ Σˢ t H
Σˢ-cong zero e = e []
Σˢ-cong (suc t) e = Σˢ-cong t (λ S → +-cong (e (S ∷ʳ false)) (e (S ∷ʳ true)))

Σˢ-+ : ∀ t (G H : Vec Bool t → Carrier) → Σˢ t (λ S → G S + H S) ≈ Σˢ t G + Σˢ t H
Σˢ-+ zero G H = refl
Σˢ-+ (suc t) G H = trans (Σˢ-cong t (λ S → solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl
    (G (S ∷ʳ false)) (H (S ∷ʳ false)) (G (S ∷ʳ true)) (H (S ∷ʳ true))))
  (Σˢ-+ t (λ S → G (S ∷ʳ false) + G (S ∷ʳ true)) (λ S → H (S ∷ʳ false) + H (S ∷ʳ true)))

Σˢ-*ˡ : ∀ t a (G : Vec Bool t → Carrier) → Σˢ t (λ S → a * G S) ≈ a * Σˢ t G
Σˢ-*ˡ zero a G = refl
Σˢ-*ˡ (suc t) a G = trans (Σˢ-cong t (λ S → sym (distribˡ a _ _))) (Σˢ-*ˡ t a (λ S → G (S ∷ʳ false) + G (S ∷ʳ true)))

------------------------------------------------------------------------
-- The recurrence.

private
  -- Z f S: the summand of P t f.
  Z : ∀ {t} → ℕ → Vec Bool t → Carrier
  Z {t} f S = ind ((count S ≡ᵇ f) ∧ (firstOr 0 S t <ᵇ k)) * wt 0 false S

  ≡ᵇ-true : ∀ {m n} → (m ≡ᵇ n) ≡ true → m ≡ n
  ≡ᵇ-true {m} {n} e = ℕP.≡ᵇ⇒≡ m n (T-true e)

  <ᵇ-step : ∀ t → (suc t <ᵇ k) ≡ true → (t <ᵇ k) ≡ true
  <ᵇ-step t e = T⇒true (ℕP.<⇒<ᵇ (ℕP.<-trans (ℕP.n<1+n t) (ℕP.<ᵇ⇒< (suc t) k (T-true e))))
    where
    T⇒true : ∀ {b} → Data.Bool.Base.T b → b ≡ true
    T⇒true {true} _ = P.refl

  ind-∧ : ∀ a b → ind (a ∧ b) ≈ ind a * ind b
  ind-∧ true b = sym (*-identityˡ _)
  ind-∧ false b = sym (zeroˡ _)

  -- The constant factor of a newly selected block after f earlier ones.
  new : ℕ → ℕ → Carrier
  new t f = if f ≡ᵇ 0 then W t else L t

  any-count : ∀ {t} (S : Vec Bool t) f → count S ≡ f → term t (any S) true ≡ new t f
  any-count S zero e rewrite e = P.refl
  any-count S (suc f) e rewrite e = P.refl

  -- f = 0: only the unselected extension of the empty pattern survives.
  zero-false : ∀ {t} (S : Vec Bool t) →
    ind ((count S ≡ᵇ 0) ∧ (firstOr 0 S (suc t) <ᵇ k)) * (wt 0 false S * V t)
      ≈ ind (suc t <ᵇ k) * (V t * (ind ((count S ≡ᵇ 0) ∧ (firstOr 0 S t <ᵇ k)) * wt 0 false S))
  zero-false {t} S with count S ≡ᵇ 0 in e
  ... | false = trans (zeroˡ _) (sym (trans (*-congˡ (trans (*-congˡ (zeroˡ _)) (zeroʳ _))) (zeroʳ _)))
  ... | true rewrite firstOr-none 0 S (suc t) (≡ᵇ-true e) | firstOr-none 0 S t (≡ᵇ-true e) with suc t <ᵇ k in e₂
  ...   | false = trans (zeroˡ _) (sym (zeroˡ _))
  ...   | true rewrite <ᵇ-step t e₂ = solve 2 (λ w v → con 1 :* (w :* v) := con 1 :* (v :* (con 1 :* w))) refl (wt 0 false S) (V t)

  -- f = f′ + 1, unselected last block: the first index is unchanged.
  suc-false : ∀ {t} f (S : Vec Bool t) →
    ind ((count S ≡ᵇ suc f) ∧ (firstOr 0 S (suc t) <ᵇ k)) * (wt 0 false S * V t)
      ≈ V t * (ind ((count S ≡ᵇ suc f) ∧ (firstOr 0 S t <ᵇ k)) * wt 0 false S)
  suc-false {t} f S with count S ≡ᵇ suc f in e
  ... | false = trans (zeroˡ _) (sym (trans (*-congˡ (zeroˡ _)) (zeroʳ _)))
  ... | true rewrite firstOr-some 0 S (suc t) t (λ z → ℕP.0≢1+n (P.trans (P.sym z) (≡ᵇ-true e))) =
    solve 3 (λ i w v → i :* (w :* v) := v :* (i :* w)) refl (ind (firstOr 0 S t <ᵇ k)) (wt 0 false S) (V t)

  -- Selected last block: count goes up by one, the factor is W or L.
  suc-true : ∀ {t} f (S : Vec Bool t) →
    ind ((count S ≡ᵇ f) ∧ (firstOr 0 S t <ᵇ k)) * (wt 0 false S * term t (any S) true)
      ≈ new t f * (ind ((count S ≡ᵇ f) ∧ (firstOr 0 S t <ᵇ k)) * wt 0 false S)
  suc-true {t} f S with count S ≡ᵇ f in e
  ... | false = trans (zeroˡ _) (sym (trans (*-congˡ (zeroˡ _)) (zeroʳ _)))
  ... | true rewrite any-count S f (≡ᵇ-true e) =
    solve 3 (λ i w n → i :* (w :* n) := n :* (i :* w)) refl (ind (firstOr 0 S t <ᵇ k)) (wt 0 false S) (new t f)

  -- Rewrite the extensions of S.
  ext-false : ∀ {t} f (S : Vec Bool t) → Z {suc t} f (S ∷ʳ false) ≈
    ind ((count S ≡ᵇ f) ∧ (firstOr 0 S (suc t) <ᵇ k)) * (wt 0 false S * V t)
  ext-false {t} f S = *-cong (reflexive (P.cong₂ (λ c d → ind ((c ≡ᵇ f) ∧ (d <ᵇ k))) (count-false S) (firstOr-false 0 S (suc t))))
    (wt-snoc 0 false S false)

  ext-true : ∀ {t} f (S : Vec Bool t) → Z {suc t} f (S ∷ʳ true) ≈
    ind ((suc (count S) ≡ᵇ f) ∧ (firstOr 0 S t <ᵇ k)) * (wt 0 false S * term t (any S) true)
  ext-true {t} f S = *-cong (reflexive (P.cong₂ (λ c d → ind ((c ≡ᵇ f) ∧ (d <ᵇ k))) (count-true S) (firstOr-true 0 S (suc t))))
    (wt-snoc 0 false S true)

recurrence : ∀ t f → D t f ≈ P t f
recurrence zero zero = sym (*-identityʳ _)
recurrence zero (suc f) = sym (*-identityʳ _)
recurrence (suc t) zero = sym (begin
  Σˢ t (λ S → Z {suc t} 0 (S ∷ʳ false) + Z {suc t} 0 (S ∷ʳ true))
    ≈⟨ Σˢ-cong t (λ S → trans (+-cong (trans (ext-false 0 S) (zero-false S)) (trans (ext-true 0 S) (zeroˡ _))) (+-identityʳ _)) ⟩
  Σˢ t (λ S → ind (suc t <ᵇ k) * (V t * Z {t} 0 S))
    ≈⟨ trans (Σˢ-*ˡ t (ind (suc t <ᵇ k)) _) (*-congˡ (Σˢ-*ˡ t (V t) _)) ⟩
  ind (suc t <ᵇ k) * (V t * P t 0)
    ≈⟨ *-congˡ (*-congˡ (sym (recurrence t zero))) ⟩
  D (suc t) zero ∎)
recurrence (suc t) (suc f) = sym (begin
  Σˢ t (λ S → Z {suc t} (suc f) (S ∷ʳ false) + Z {suc t} (suc f) (S ∷ʳ true))
    ≈⟨ Σˢ-cong t (λ S → +-cong (trans (ext-false (suc f) S) (suc-false f S)) (trans (ext-true (suc f) S) (suc-true f S))) ⟩
  Σˢ t (λ S → V t * Z {t} (suc f) S + new t f * Z {t} f S)
    ≈⟨ trans (Σˢ-+ t _ _) (+-cong (Σˢ-*ˡ t (V t) _) (Σˢ-*ˡ t (new t f) _)) ⟩
  V t * P t (suc f) + new t f * P t f
    ≈⟨ +-cong (*-congˡ (sym (recurrence t (suc f)))) (*-congˡ (sym (recurrence t f))) ⟩
  D (suc t) (suc f) ∎)
