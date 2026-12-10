{-# OPTIONS --safe --without-K #-}
-- Selecting one of finitely many ring homomorphisms.
--
-- Let η₀, …, η_{n-1} : A → R be ring homomorphisms with ηⱼ(ι r) = r for a
-- map ι : R → A (for an R-algebra A, ι is the structure map), and let
-- a ∈ A. Fix t and put Dₜ = ∏_{j ≠ t} (ηₜ(a) − ηⱼ(a)). If Dₜ·c = C, the
-- element q = ι(c) · ∏_{j ≠ t} (a − ι(ηⱼ(a))) satisfies ηₜ(q) = C and
-- ηᵢ(q) = 0 for i ≠ t (`select-self`, `select-other`). No inverse is used:
-- the divisibility witness c is data.
-- Provenance:
--   TauCetiProject/TauCeti e84b508324fd0391cea732ce74fb4c3d597edc83,
--   TauCeti/Algebra/Algebra/Hom/Interpolation.lean,
--   `TauCeti.exists_forall_algHom_apply_eq_ite_of_prod_sub_dvd`
--   (direct port with an explicit witness; A is a commutative ring and the
--   algebra structure is reduced to the condition ηⱼ ∘ ι = id);
--   original source: lsernau/grh-lean, `New.Selmer.exists_apply_eq_ite_of_prod_dvd`
--   (not inspected; cited by TauCeti).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.Selector {a ℓa r ℓr} (A : CommutativeRing a ℓa) (R : CommutativeRing r ℓr) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Morphism.Structures using (module RingMorphisms)
open RingMorphisms (CommutativeRing.rawRing A) (CommutativeRing.rawRing R) using (IsRingHomomorphism)

module A = CommutativeRing A
module R = CommutativeRing R

-- Finite products ∏_{j < n} f j.
module Product {c ℓ} (S : CommutativeRing c ℓ) where
  open CommutativeRing S hiding (zero)
  prod : ∀ {n} → (Fin n → Carrier) → Carrier
  prod {zero} f = 1#
  prod {suc n} f = f zero * prod (λ j → f (suc j))

  prod-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ j → f j ≈ g j) → prod f ≈ prod g
  prod-cong {zero} e = refl
  prod-cong {suc n} e = *-cong (e zero) (prod-cong (λ j → e (suc j)))

  -- A zero factor kills the product.
  prod-zero : ∀ {n} (f : Fin n → Carrier) k → f k ≈ 0# → prod f ≈ 0#
  prod-zero f zero e = trans (*-congʳ e) (zeroˡ _)
  prod-zero f (suc k) e = trans (*-congˡ (prod-zero (λ j → f (suc j)) k e)) (zeroʳ _)

open Product A renaming (prod to ∏ᴬ) using ()
open Product R renaming (prod to ∏ᴿ; prod-cong to ∏ᴿ-cong; prod-zero to ∏ᴿ-zero) using ()

-- Factor j of the product, with the factor at t replaced by 1.
skip : ∀ {c ℓ} (S : CommutativeRing c ℓ) {n} (t : Fin n) → (Fin n → CommutativeRing.Carrier S) → Fin n → CommutativeRing.Carrier S
skip S t f j with j ≟ t
... | yes _ = CommutativeRing.1# S
... | no _ = f j

module _ {n} (η : Fin n → A.Carrier → R.Carrier) (hom : ∀ j → IsRingHomomorphism (η j))
  (ι : R.Carrier → A.Carrier) (section : ∀ j x → η j (ι x) R.≈ x) (x : A.Carrier) (t : Fin n) where

  -- Dₜ = ∏_{j ≠ t} (ηₜ(x) − ηⱼ(x)).
  D : R.Carrier
  D = ∏ᴿ (skip R t (λ j → η t x R.- η j x))

  select : R.Carrier → A.Carrier
  select c = ι c A.* ∏ᴬ (skip A t (λ j → x A.- ι (η j x)))

  private
    module H (i : Fin n) = IsRingHomomorphism (hom i)

    η-prod : ∀ i {m} (f : Fin m → A.Carrier) → η i (∏ᴬ f) R.≈ ∏ᴿ (λ j → η i (f j))
    η-prod i {zero} f = H.1#-homo i
    η-prod i {suc m} f = R.trans (H.*-homo i (f zero) (∏ᴬ (λ j → f (suc j))))
      (R.*-congˡ (η-prod i (λ j → f (suc j))))

    η-factor : ∀ i j → η i (skip A t (λ j → x A.- ι (η j x)) j) R.≈ skip R t (λ j → η i x R.- η j x) j
    η-factor i j with j ≟ t
    ... | yes _ = H.1#-homo i
    ... | no _ = R.trans (H.+-homo i x (A.- ι (η j x)))
                   (R.+-congˡ (R.trans (H.-‿homo i (ι (η j x))) (R.-‿cong (section i (η j x)))))

  -- ηᵢ(select c) = c · ∏_{j ≠ t} (ηᵢ(x) − ηⱼ(x)).
  select-eval : ∀ i c → η i (select c) R.≈ c R.* ∏ᴿ (skip R t (λ j → η i x R.- η j x))
  select-eval i c = R.trans (H.*-homo i (ι c) _)
    (R.*-cong (section i c) (R.trans (η-prod i (skip A t (λ j → x A.- ι (η j x)))) (∏ᴿ-cong (η-factor i))))

  select-self : ∀ c C → D R.* c R.≈ C → η t (select c) R.≈ C
  select-self c C e = R.trans (select-eval t c) (R.trans (R.*-comm c D) e)

  select-other : ∀ c i → ¬ i ≡ t → η i (select c) R.≈ R.0#
  select-other c i i≢t = R.trans (select-eval i c)
    (R.trans (R.*-congˡ (∏ᴿ-zero _ i factor)) (R.zeroʳ c))
    where
    factor : skip R t (λ j → η i x R.- η j x) i R.≈ R.0#
    factor with i ≟ t
    ... | yes i≡t = ⊥-elim (i≢t i≡t)
      where open import Data.Empty using (⊥-elim)
    ... | no _ = R.-‿inverseʳ (η i x)
