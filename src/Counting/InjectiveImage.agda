{-# OPTIONS --safe --without-K #-}
-- The image of an injective map Fin n → Fin m has exactly n elements.
--
-- Membership in the image is decidable (`image`: search all x for f x = y).
-- Then |image f| = n (`image-count`), from two instances of
-- `Counting.SubsetInjection.subset-injection`: f maps Fin n injectively
-- into the image, and the chosen preimage maps the image injectively into
-- Fin n. Consequently n ≤ m (`injective-≤`), the pigeonhole principle
-- for injective maps between different finite types.
module Counting.InjectiveImage where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Fin.Properties using (any?; _≟_)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid using (sum)
open import Counting.FreeOrbits using ([_])
open import Counting.SubsetInjection using (subset-injection)
import Data.Nat.Properties

module _ {n m} (f : Fin n → Fin m) where

  image : Fin m → Bool
  image y = does (any? (λ x → f x ≟ y))

  private
    hit : ∀ x → image (f x) ≡ true
    hit x with any? (λ x′ → f x′ ≟ f x)
    ... | yes _ = refl
    ... | no none = Data.Empty.⊥-elim (none (x , refl))
      where import Data.Empty

  all : ∀ {k} → sum {k} (λ _ → [ true ]) ≡ k
  all {zero} = refl
  all {suc k} = cong suc (all {k})

  image-count : Injective _≡_ _≡_ f → sum (λ y → [ image y ]) ≡ n
  image-count inj = ≤-antisym upper lower
    where
    lower : n ≤ sum (λ y → [ image y ])
    lower = ≤-trans (≤-reflexive (sym (all {n})))
      (subset-injection (λ _ → true) image f (λ x _ → hit x) (λ x x′ _ _ e → inj e))
    upper : sum (λ y → [ image y ]) ≤ n
    upper = upper′ f
      where
      none : ∀ {k} → sum {k} (λ _ → [ false ]) ≡ 0
      none {zero} = refl
      none {suc k} = none {k}
      -- The chosen preimage, defaulting to some point of a nonempty domain.
      choose : ∀ {k} {g : Fin (suc k) → Fin m} {y} → Dec (∃ λ x → g x ≡ y) → Fin (suc k)
      choose (yes (x , _)) = x
      choose (no _) = F.zero
      choose-spec : ∀ {k} {g : Fin (suc k) → Fin m} {y} (d : Dec (∃ λ x → g x ≡ y)) → does d ≡ true → g (choose d) ≡ y
      choose-spec (yes (x , e)) _ = e
      choose-spec (no _) ()
      pre : ∀ {k} (g : Fin (suc k) → Fin m) → Fin m → Fin (suc k)
      pre g y = choose (any? (λ x → g x ≟ y))
      pre-spec : ∀ {k} (g : Fin (suc k) → Fin m) y → does (any? (λ x → g x ≟ y)) ≡ true → g (pre g y) ≡ y
      pre-spec g y = choose-spec (any? (λ x → g x ≟ y))
      upper′ : ∀ {k} (g : Fin k → Fin m) →
        sum (λ y → [ does (any? (λ x → g x ≟ y)) ]) ≤ k
      upper′ {zero} g = ≤-reflexive (none {m})
      upper′ {suc k} g = ≤-trans (subset-injection (λ y → does (any? (λ x → g x ≟ y))) (λ _ → true) (pre g)
          (λ _ _ → refl)
          (λ y y′ py py′ e → trans (sym (pre-spec g y py)) (trans (cong g e) (pre-spec g y′ py′))))
        (≤-reflexive (all {suc k}))

  -- Pigeonhole: an injection Fin n → Fin m forces n ≤ m.
  injective-≤ : Injective _≡_ _≡_ f → n ≤ m
  injective-≤ inj = ≤-trans (≤-reflexive (sym (image-count inj)))
    (≤-trans (subset-injection image (λ _ → true) (λ y → y) (λ _ _ → refl) (λ _ _ _ _ e → e)) (≤-reflexive (all {m})))

private
  -- x ↦ 2x on Fin 3 → Fin 6 hits 3 points.
  double : Fin 3 → Fin 6
  double F.zero = F.zero
  double (F.suc F.zero) = F.suc (F.suc F.zero)
  double (F.suc (F.suc F.zero)) = F.suc (F.suc (F.suc (F.suc F.zero)))

  _ : sum (λ y → [ image double y ]) ≡ 3
  _ = refl
