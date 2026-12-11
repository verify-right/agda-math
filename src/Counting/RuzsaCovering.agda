{-# OPTIONS --safe --without-K #-}
-- Ruzsa's covering lemma with explicit witnesses.
--
-- For finite A, B in a finite abelian group with b₀ ∈ B, scan the group
-- elements in order and keep a ∈ A when a + B meets no translate t + B
-- already kept (`representatives`). The kept set T satisfies:
--   * T ⊆ A                                             (`representatives-⊆`);
--   * the translates t + B, t ∈ T, are pairwise disjoint (`disjoint`), so
--     (t, b) ↦ t + b is injective and |T|·|B| ≤ |A + B|  (`covering-size`);
--   * by maximality every a ∈ A is t + b − b′ with t ∈ T, b, b′ ∈ B, and
--     `covering` returns t, b, b′ with a + b′ = t + b.
-- So A ⊆ T + (B − B) with |T| ≤ |A + B| / |B|.
-- Related formalization: Mathlib `Finset.ruzsa_covering_add`
-- (Mathlib/Combinatorics/Additive/RuzsaCovering.lean), which proves the
-- existence of T classically; here T and the witnesses are computed.
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Counting.RuzsaCovering {n : ℕ} (G : Group n) where

open import Data.Nat.Base using (_*_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties as FinP using (any?)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
import Data.Bool.Properties as BoolP
open import Data.List.Base using (List; []; _∷_; allFin)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using () renaming (Group to GroupBundle)
import Algebra.Properties.Group as GP
open import Algebra.Structures using (IsAbelianGroup)
open import Counting.ProductInjection using (Subset; size; product-injection)

open Group G using (_∙_; e; neg; laws)

private
  bundle : GroupBundle _ _
  bundle = record { isGroup = IsAbelianGroup.isGroup laws }

  cancelˡ : ∀ t {b b′} → t ∙ b ≡ t ∙ b′ → b ≡ b′
  cancelˡ t eq = GP.∙-cancelˡ bundle t _ _ eq

-- The sumset A + B.
Sum : Subset n → Subset n → Fin n → Set
Sum A B z = ∃ λ a → ∃ λ b → A a ≡ true × B b ≡ true × a ∙ b ≡ z

sumset : Subset n → Subset n → Subset n
sumset A B z = does (any? λ a → any? λ b → (A a BoolP.≟ true) ×? ((B b BoolP.≟ true) ×? (a ∙ b FinP.≟ z)))

private
  sum-member : ∀ {A B z} → Sum A B z → sumset A B z ≡ true
  sum-member {A} {B} {z} w with (any? λ a → any? λ b → (A a BoolP.≟ true) ×? ((B b BoolP.≟ true) ×? (a ∙ b FinP.≟ z)))
  ... | yes _ = refl
  ... | no ¬w = ⊥-elim (¬w (proj₁ w , proj₁ (proj₂ w) , proj₂ (proj₂ w)))

module _ (A B : Subset n) (b₀ : Fin n) (b₀∈B : B b₀ ≡ true) where

  -- a + b′ = t + b, i.e. a = t + b − b′.
  Covered : Subset n → Fin n → Set
  Covered T a = ∃ λ t → ∃ λ b → ∃ λ b′ → T t ≡ true × B b ≡ true × B b′ ≡ true × a ∙ b′ ≡ t ∙ b

  -- a + B meets t + B for some t ∈ T.
  Clash : Subset n → Fin n → Set
  Clash T a = ∃ λ t → ∃ λ b → ∃ λ b′ → T t ≡ true × B b ≡ true × B b′ ≡ true × t ∙ b ≡ a ∙ b′

  clash? : ∀ T a → Dec (Clash T a)
  clash? T a = any? λ t → any? λ b → any? λ b′ →
    (T t BoolP.≟ true) ×? ((B b BoolP.≟ true) ×? ((B b′ BoolP.≟ true) ×? (t ∙ b FinP.≟ a ∙ b′)))

  Disjoint : Subset n → Set
  Disjoint T = ∀ {t t′ b b′} → T t ≡ true → T t′ ≡ true → B b ≡ true → B b′ ≡ true → t ∙ b ≡ t′ ∙ b′ → t ≡ t′

  insert : Subset n → Fin n → Subset n
  insert T a x = T x ∨ does (x FinP.≟ a)

  private
    inserted : ∀ T a x → insert T a x ≡ true → T x ≡ true ⊎ x ≡ a
    inserted T a x p with T x | x FinP.≟ a
    ... | true | _ = inj₁ refl
    ... | false | yes x≡a = inj₂ x≡a

    keeps : ∀ T a x → T x ≡ true → insert T a x ≡ true
    keeps T a x p rewrite p = refl

    adds : ∀ T a → insert T a a ≡ true
    adds T a with a FinP.≟ a
    ... | yes _ = BoolP.∨-zeroʳ (T a)
    ... | no ¬p = ⊥-elim (¬p refl)

  -- One scan step: keep a when a ∈ A and a + B is disjoint from the kept translates.
  add : (T : Subset n) (a : Fin n) → Bool → Dec (Clash T a) → Subset n
  add T a true (no _) = insert T a
  add T a _ _ = T

  step : Subset n → Fin n → Subset n
  step T a = add T a (A a) (clash? T a)

  scan : List (Fin n) → Subset n → Subset n
  scan [] T = T
  scan (a ∷ as) T = scan as (step T a)

  representatives : Subset n
  representatives = scan (allFin n) (λ _ → false)

  -- T ⊆ A and the translates of B by T are pairwise disjoint.
  Good : Subset n → Set
  Good T = (∀ x → T x ≡ true → A x ≡ true) × Disjoint T

  private
    add-grows : ∀ T a c d x → T x ≡ true → add T a c d x ≡ true
    add-grows T a true (no _) x p = keeps T a x p
    add-grows T a true (yes _) x p = p
    add-grows T a false d x p = p

    scan-grows : ∀ as T x → T x ≡ true → scan as T x ≡ true
    scan-grows [] T x p = p
    scan-grows (a ∷ as) T x p = scan-grows as (step T a) x (add-grows T a (A a) (clash? T a) x p)

    add-good : ∀ T a {c} → A a ≡ c → (d : Dec (Clash T a)) → Good T → Good (add T a c d)
    add-good T a {true} pa (no ¬c) (⊆A , disj) = ⊆A′ , disj′
      where
      ⊆A′ : ∀ x → insert T a x ≡ true → A x ≡ true
      ⊆A′ x p with inserted T a x p
      ... | inj₁ q = ⊆A x q
      ... | inj₂ refl = pa
      disj′ : Disjoint (insert T a)
      disj′ {t} {t′} {b} {b′} p p′ pb pb′ eq with inserted T a t p | inserted T a t′ p′
      ... | inj₁ q | inj₁ q′ = disj q q′ pb pb′ eq
      ... | inj₂ refl | inj₂ refl = refl
      ... | inj₁ q | inj₂ refl = ⊥-elim (¬c (t , b , b′ , q , pb , pb′ , eq))
      ... | inj₂ refl | inj₁ q′ = ⊥-elim (¬c (t′ , b′ , b , q′ , pb′ , pb , sym eq))
    add-good T a {true} pa (yes _) g = g
    add-good T a {false} pa d g = g

    scan-good : ∀ as T → Good T → Good (scan as T)
    scan-good [] T g = g
    scan-good (a ∷ as) T g = scan-good as (step T a) (add-good T a refl (clash? T a) g)

    add-covers : ∀ T a {c} (d : Dec (Clash T a)) → c ≡ true → Covered (add T a c d) a
    add-covers T a (yes (t , b , b′ , pt , pb , pb′ , eq)) refl = t , b , b′ , pt , pb , pb′ , sym eq
    add-covers T a (no _) refl = a , b₀ , b₀ , adds T a , b₀∈B , b₀∈B , refl

    covered-mono : ∀ {T T′ a} → (∀ x → T x ≡ true → T′ x ≡ true) → Covered T a → Covered T′ a
    covered-mono m (t , b , b′ , pt , rest) = t , b , b′ , m t pt , rest

    scan-covers : ∀ as T a → a ∈ as → A a ≡ true → Covered (scan as T) a
    scan-covers (a ∷ as) T .a (here refl) pa = covered-mono (scan-grows as (step T a)) (add-covers T a (clash? T a) pa)
    scan-covers (x ∷ as) T a (there m) pa = scan-covers as (step T x) a m pa

    good : Good representatives
    good = scan-good (allFin n) _ ((λ _ ()) , (λ ()))

  representatives-⊆ : ∀ t → representatives t ≡ true → A t ≡ true
  representatives-⊆ = proj₁ good

  disjoint : Disjoint representatives
  disjoint = proj₂ good

  covering : ∀ a → A a ≡ true → Covered representatives a
  covering a pa = scan-covers (allFin n) _ a (∈-allFin a) pa

  covering-size : size representatives * size B ≤ size (sumset A B)
  covering-size = product-injection representatives B (sumset A B) _∙_
    (λ t b pt pb → sum-member (t , b , representatives-⊆ t pt , pb , refl))
    (λ t b t′ b′ pt pb pt′ pb′ eq → let t≡ = disjoint pt pt′ pb pb′ eq in
      t≡ , cancelˡ t′ (trans (cong (_∙ b) (sym t≡)) eq))
