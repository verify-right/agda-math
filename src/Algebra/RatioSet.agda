{-# OPTIONS --safe --without-K #-}
-- Ratio sets and intersections of scaled subspaces.
--
-- Let K be a field and U, V ⊆ K. The ratio set is
--   R = {u/v : u ∈ U∖0, v ∈ V∖0},
-- written without division: x ∈ R iff x·v = u for some such u, v (`InR`).
-- For r ≠ 0, 1 put ρ(r) = r/(1 − r) (`ρ`). Then
--   * ρ is injective (`ρ-injective`): cross-multiplying gives
--     r(1 − s) = s(1 − r), so r = s;
--   * (1 − r)U ∩ rV contains a nonzero point iff ρ(r) ∈ R (`meet⇔ratio`):
--     x = (1 − r)u = r·v ≠ 0 means u/v = r/(1 − r).
-- For U and V spanned by independent families over a subring F (ring map
-- ι : F → K), if the intersection (1 − r)U ∩ rV is {0} then the scaled
-- family ((1 − r)u_i, r·v_j) is independent (`scaled-independent`): a
-- relation splits into x = (1 − r)Σαᵢuᵢ = r·Σ(−βⱼ)vⱼ in the intersection.
-- The counting bounds are in `Counting.RatioSet`.
-- Source: ePrint 2026/2880, Section 5.1, Theorem 6 and its proof.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Algebra.RatioSet {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Relation.Unary using (Pred)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Algebra.Morphism.Structures using (module RingMorphisms)
open ≡-Reasoning

K : CommutativeRing _ _
K = record { isCommutativeRing = isField }

open CommutativeRing K renaming (Carrier to Kc) hiding (refl; sym; trans)
open import Ring.IntegerSolver K using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)

private
  inv : ∀ x → x ≢ 0# → Kc
  inv x ne = proj₁ (inverse x ne)

  inv-r : ∀ x (ne : x ≢ 0#) → x * inv x ne ≡ 1#
  inv-r x ne = proj₂ (inverse x ne)

  -- Cancel a nonzero factor: c·x = c·y ⇒ x = y.
  cancel : ∀ c (ne : c ≢ 0#) {x y} → c * x ≡ c * y → x ≡ y
  cancel c ne {x} {y} e = begin
    x                      ≡⟨ sym (trans (cong (_* x) (inv-r c ne)) (*-identityˡ x)) ⟩
    (c * i) * x            ≡⟨ solve 3 (λ c i x → (c :* i) :* x := i :* (c :* x)) refl c i x ⟩
    i * (c * x)            ≡⟨ cong (i *_) e ⟩
    i * (c * y)            ≡⟨ solve 3 (λ c i y → i :* (c :* y) := (c :* i) :* y) refl c i y ⟩
    (c * i) * y            ≡⟨ trans (cong (_* y) (inv-r c ne)) (*-identityˡ y) ⟩
    y ∎
    where i = inv c ne

  -- A field has no zero divisors.
  product-nonzero : ∀ {x y} → x ≢ 0# → y ≢ 0# → x * y ≢ 0#
  product-nonzero {x} {y} nx ny xy = ny (cancel x nx (trans xy (sym (zeroʳ x))))

------------------------------------------------------------------------
-- The ratio set and the map ρ(r) = r/(1 − r)

module _ {p} (U V : Pred Kc p) where

  -- x ∈ R iff x = u/v for some nonzero u ∈ U, v ∈ V.
  InR : Kc → Set p
  InR x = Σ Kc λ u → Σ Kc λ v → U u × V v × u ≢ 0# × v ≢ 0# × x * v ≡ u

  -- The intersection (1 − r)U ∩ rV contains a nonzero point.
  Meets : Kc → Set p
  Meets r = Σ Kc λ u → Σ Kc λ v → U u × V v × (1# - r) * u ≡ r * v × (1# - r) * u ≢ 0#

ρ : ∀ r → 1# - r ≢ 0# → Kc
ρ r ne = r * inv (1# - r) ne

ρ-injective : ∀ r s (nr : 1# - r ≢ 0#) (ns : 1# - s ≢ 0#) → ρ r nr ≡ ρ s ns → r ≡ s
ρ-injective r s nr ns e = begin
  r                                ≡⟨ solve 2 (λ r s → r := r :* (one :+ :- s) :+ r :* s) refl r s ⟩
  r * (1# - s) + r * s             ≡⟨ cong (_+ r * s) cross ⟩
  s * (1# - r) + r * s             ≡⟨ solve 2 (λ r s → s :* (one :+ :- r) :+ r :* s := s) refl r s ⟩
  s ∎
  where
  one = con (+ 1)
  i = inv (1# - r) nr
  j = inv (1# - s) ns
  cross : r * (1# - s) ≡ s * (1# - r)
  cross = begin
    r * (1# - s)                         ≡⟨ trans (cong (_* (1# - s)) (sym (*-identityʳ r))) (cong (λ t → (r * t) * (1# - s)) (sym (inv-r (1# - r) nr))) ⟩
    (r * ((1# - r) * i)) * (1# - s)      ≡⟨ solve 4 (λ r a i b → (r :* (a :* i)) :* b := ((r :* i) :* a) :* b) refl r (1# - r) i (1# - s) ⟩
    ((r * i) * (1# - r)) * (1# - s)      ≡⟨ cong (λ t → (t * (1# - r)) * (1# - s)) e ⟩
    ((s * j) * (1# - r)) * (1# - s)      ≡⟨ solve 4 (λ s j a b → ((s :* j) :* a) :* b := (s :* (b :* j)) :* a) refl s j (1# - r) (1# - s) ⟩
    (s * ((1# - s) * j)) * (1# - r)      ≡⟨ cong (λ t → (s * t) * (1# - r)) (inv-r (1# - s) ns) ⟩
    (s * 1#) * (1# - r)                  ≡⟨ cong (_* (1# - r)) (*-identityʳ s) ⟩
    s * (1# - r) ∎

module _ {p} (U V : Pred Kc p) where

  meet⇔ratio : ∀ r (nr : 1# - r ≢ 0#) → (Meets U V r → InR U V (ρ r nr)) × (InR U V (ρ r nr) → Meets U V r)
  meet⇔ratio r nr = there , back
    where
    i = inv (1# - r) nr
    there : Meets U V r → InR U V (ρ r nr)
    there (u , v , Uu , Vv , e , nz) = u , v , Uu , Vv ,
      (λ u0 → nz (trans (cong ((1# - r) *_) u0) (zeroʳ _))) ,
      (λ v0 → nz (trans e (trans (cong (r *_) v0) (zeroʳ r)))) ,
      sym (begin
        u                          ≡⟨ sym (trans (cong (_* u) (inv-r (1# - r) nr)) (*-identityˡ u)) ⟩
        ((1# - r) * i) * u         ≡⟨ solve 3 (λ a i u → (a :* i) :* u := i :* (a :* u)) refl (1# - r) i u ⟩
        i * ((1# - r) * u)         ≡⟨ cong (i *_) e ⟩
        i * (r * v)                ≡⟨ solve 3 (λ i r v → i :* (r :* v) := (r :* i) :* v) refl i r v ⟩
        (r * i) * v ∎)
    back : InR U V (ρ r nr) → Meets U V r
    back (u , v , Uu , Vv , nu , nv , e) = u , v , Uu , Vv , equal , product-nonzero nr nu
      where
      equal : (1# - r) * u ≡ r * v
      equal = begin
        (1# - r) * u               ≡⟨ cong ((1# - r) *_) (sym e) ⟩
        (1# - r) * ((r * i) * v)   ≡⟨ solve 4 (λ a r i v → a :* ((r :* i) :* v) := (a :* i) :* (r :* v)) refl (1# - r) r i v ⟩
        ((1# - r) * i) * (r * v)   ≡⟨ trans (cong (_* (r * v)) (inv-r (1# - r) nr)) (*-identityˡ _) ⟩
        r * v ∎

------------------------------------------------------------------------
-- Independence of the scaled families

module Scaled {f ℓf} {F : CommutativeRing f ℓf} {ι : CommutativeRing.Carrier F → Kc}
  (hom : RingMorphisms.IsRingHomomorphism (CommutativeRing.rawRing F) (CommutativeRing.rawRing K) ι)
  {a b : _} (us : Fin a → Kc) (vs : Fin b → Kc) where
  private
    module F = CommutativeRing F
  open RingMorphisms.IsRingHomomorphism hom using (-‿homo)
  open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
  open import Matrix.Ring ring using (sum-neg)

  -- Σᵢ ι(αᵢ)·wᵢ.
  span : ∀ {n} → (Fin n → F.Carrier) → (Fin n → Kc) → Kc
  span α w = sum (λ i → ι (α i) * w i)

  Independent : ∀ {n} → (Fin n → Kc) → Set _
  Independent w = ∀ α → span α w ≡ 0# → ∀ i → α i F.≈ F.0#

  -- (1 − r)U ∩ rV = {0} for U = span us, V = span vs.
  Trivial : Kc → Set _
  Trivial r = ∀ α β → (1# - r) * span α us ≡ r * span β vs → (1# - r) * span α us ≡ 0#

  private
    scale : ∀ {n} c (α : Fin n → F.Carrier) w → sum (λ i → ι (α i) * (c * w i)) ≡ c * span α w
    scale {n} c α w = trans (sum-cong-≋ {n} (λ i → solve 3 (λ x c u → x :* (c :* u) := c :* (x :* u)) refl (ι (α i)) c (w i)))
      (sym (*-distribˡ-sum {n} c _))

    negate : ∀ {n} (β : Fin n → F.Carrier) w → span (λ j → F.- β j) w ≡ - span β w
    negate {n} β w = trans (sum-cong-≋ {n} (λ j → trans (cong (_* w j) (-‿homo (β j))) (solve 2 (λ x u → (:- x) :* u := :- (x :* u)) refl (ι (β j)) (w j))))
      (sum-neg (λ j → ι (β j) * w j))

  scaled-independent : ∀ r → 1# - r ≢ 0# → r ≢ 0# → Independent us → Independent vs → Trivial r →
    ∀ α β → sum (λ i → ι (α i) * ((1# - r) * us i)) + sum (λ j → ι (β j) * (r * vs j)) ≡ 0# →
    (∀ i → α i F.≈ F.0#) × (∀ j → β j F.≈ F.0#)
  scaled-independent r nr n0 indU indV triv α β rel = indU α A0 , indV β B0
    where
    Sα = span α us
    Sβ = span β vs
    rel′ : (1# - r) * Sα + r * Sβ ≡ 0#
    rel′ = trans (sym (cong₂ _+_ (scale (1# - r) α us) (scale r β vs))) rel
    meet : (1# - r) * Sα ≡ r * span (λ j → F.- β j) vs
    meet = begin
      (1# - r) * Sα                 ≡⟨ solve 3 (λ x y z → x := (x :+ y) :+ :- y) refl ((1# - r) * Sα) (r * Sβ) 0# ⟩
      ((1# - r) * Sα + r * Sβ) + - (r * Sβ) ≡⟨ cong (_+ - (r * Sβ)) rel′ ⟩
      0# + - (r * Sβ)               ≡⟨ solve 2 (λ r b → con (+ 0) :+ :- (r :* b) := r :* (:- b)) refl r Sβ ⟩
      r * - Sβ                      ≡⟨ cong (r *_) (sym (negate β vs)) ⟩
      r * span (λ j → F.- β j) vs ∎
    zero-A : (1# - r) * Sα ≡ 0#
    zero-A = triv α (λ j → F.- β j) meet
    A0 : Sα ≡ 0#
    A0 = cancel (1# - r) nr (trans zero-A (sym (zeroʳ _)))
    B0 : Sβ ≡ 0#
    B0 = cancel r n0 (begin
      r * Sβ                            ≡⟨ solve 2 (λ x y → y := (x :+ y) :+ :- x) refl ((1# - r) * Sα) (r * Sβ) ⟩
      ((1# - r) * Sα + r * Sβ) + - ((1# - r) * Sα) ≡⟨ cong₂ (λ s t → s + - t) rel′ zero-A ⟩
      0# + - 0#                        ≡⟨ solve 1 (λ r → con (+ 0) :+ :- con (+ 0) := r :* con (+ 0)) refl r ⟩
      r * 0# ∎)
