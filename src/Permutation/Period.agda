{-# OPTIONS --safe --without-K #-}
-- Minimal periods of points under iteration.
--
-- Let σ : A → A with decidable equality on A, and suppose σ^(d+1)(x) = x.
-- Bounded search finds the least p ≥ 1 with σᵖ(x) = x (`period`), and
--   σⁿ(x) = x  ⇔  p ∣ n                         (`fixed⇒divides`,
--                                                 `divides⇒fixed`);
-- in particular p divides d + 1. For σ the Frobenius x ↦ x^q of a finite
-- field and x a root of an irreducible P, this is x^(qⁿ) = x ⇔ deg P ∣ n;
-- that identification of p with deg P is not proved here.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean,
--   `New.root_pow_card_pow_eq_self_iff` (abstract counterpart: any map
--   with decidable equality, period given by search). Related:
--   agda-number-theory 616ead0, src/Order/Period.agda, `period-gcd`, for
--   periods of powers in a monoid (that library is not a dependency).
module Permutation.Period where

open import Data.Nat.Base
open import Data.Nat.Properties using (+-comm; +-suc; +-identityʳ; ≤-pred; m≤n⇒m<n∨m≡n)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.DivMod using (_%_; _/_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Divisibility using (_∣_; divides; m%n≡0⇒n∣m)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality

module _ {a} {A : Set a} (σ : A → A) where

  iter : ℕ → A → A
  iter zero x = x
  iter (suc n) x = σ (iter n x)

  iter-+ : ∀ m n x → iter (m + n) x ≡ iter m (iter n x)
  iter-+ zero n x = refl
  iter-+ (suc m) n x = cong σ (iter-+ m n x)

  iter-* : ∀ q p x → iter p x ≡ x → iter (q * p) x ≡ x
  iter-* zero p x e = refl
  iter-* (suc q) p x e = trans (trans (cong (λ k → iter k x) (+-comm p (q * p))) (iter-+ (q * p) p x))
    (trans (cong (iter (q * p)) e) (iter-* q p x e))

module _ {a} {A : Set a} (σ : A → A) (_≟_ : ∀ (x y : A) → Dec (x ≡ y)) (x : A) where

  -- The least p ≥ 1 with σᵖ(x) = x, with its properties.
  record Period : Set a where
    field
      p : ℕ
      positive : 1 ≤ p
      fixed : iter σ p x ≡ x
      least : ∀ j → 1 ≤ j → j < p → iter σ j x ≢ x

  private
    -- Search j = s+1, s+2, …, d+1 (gap k = d − s), given that no j ≤ s works
    -- and d+1 works.
    search : ∀ d k s → s + k ≡ d → iter σ (suc d) x ≡ x → (∀ j → 1 ≤ j → j ≤ s → iter σ j x ≢ x) → Period
    search d k s gap hd none with iter σ (suc s) x ≟ x
    ... | yes e = record { p = suc s ; positive = s≤s z≤n ; fixed = e
                         ; least = λ j j≥1 j<p → none j j≥1 (≤-pred j<p) }
    search d zero s gap hd none | no ne = ⊥-elim (ne (subst (λ t → iter σ (suc t) x ≡ x) (sym (trans (sym (+-identityʳ s)) gap)) hd))
    search d (suc k) s gap hd none | no ne = search d k (suc s) (trans (sym (+-suc s k)) gap) hd none′
      where
      none′ : ∀ j → 1 ≤ j → j ≤ suc s → iter σ j x ≢ x
      none′ j j≥1 j≤ with m≤n⇒m<n∨m≡n j≤
      ... | inj₁ j<s+1 = none j j≥1 (≤-pred j<s+1)
      ... | inj₂ refl = ne

  period : ∀ d → iter σ (suc d) x ≡ x → Period
  period d hd = search d d 0 refl hd (λ { j j≥1 z≤n → λ _ → absurd j≥1 })
    where
    absurd : ¬ (1 ≤ 0)
    absurd ()

  module _ (P : Period) where
    open Period P

    divides⇒fixed : ∀ n → p ∣ n → iter σ n x ≡ x
    divides⇒fixed n (divides q refl) = iter-* σ q p x fixed

    fixed⇒divides : ∀ n → iter σ n x ≡ x → p ∣ n
    fixed⇒divides n e = m%n≡0⇒n∣m n p {{nonzero}} remainder
      where
      nonzero : NonZero p
      nonzero with p | positive
      ... | suc _ | _ = _
      remainder : (n % p) {{nonzero}} ≡ 0
      remainder with (n % p) {{nonzero}} in eq
      ... | zero = refl
      ... | suc r = ⊥-elim (least (suc r) (s≤s z≤n) (subst (_< p) eq (m%n<n n p {{nonzero}})) fixed-r)
        where
        fixed-r : iter σ (suc r) x ≡ x
        fixed-r = trans (cong (λ k → iter σ k x) (sym eq))
          (trans (cong (iter σ ((n % p) {{nonzero}})) (sym (iter-* σ ((n / p) {{nonzero}}) p x fixed)))
            (trans (sym (iter-+ σ ((n % p) {{nonzero}}) ((n / p) {{nonzero}} * p) x))
              (trans (cong (λ k → iter σ k x) (sym (m≡m%n+[m/n]*n n p {{nonzero}}))) e)))
