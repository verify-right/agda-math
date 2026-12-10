{-# OPTIONS --safe --without-K #-}
-- Images of maps that are constant on free orbits are small.
--
-- Let a group of size k act on Fin N freely (g·x = h·x ⇒ g = h) and let
-- f : Fin N → Fin M be constant on orbits. Every point of the image has a
-- whole orbit, of size k, in its fibre, and the fibres partition Fin N:
--   k · |im f| ≤ N                                            (`image-bound`).
-- Fibre sizes are counted, the orbit of a preimage x is injected into the
-- fibre of f x (`orbit-in-fibre`), and Σ_y |f⁻¹(y)| = N (`fibres`).
-- Source: ePrint 2026/2880, Section 5.1, Theorem 6 (the ratio set
--   R = {u/v} is an image of (U∖0)×(V∖0), constant on 𝔽_q^× orbits of size
--   q − 1, so (q − 1)|R| ≤ (q^a − 1)(q^b − 1)).
module Counting.FreeOrbits where

open import Data.Nat.Base
open import Data.Nat.Properties hiding (_≟_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_; any?; injective⇒≤)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Combinatorics.IndependentDraws +-*-commutativeSemiring using (delta)
open import Counting.Finite using (does-⇔)

[_] : Bool → ℕ
[ b ] = if b then 1 else 0

private
  Σ-ext : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
  Σ-ext {n} {f} {g} e = sum-cong-≋ {n} {f} {g} e

  Σ-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  Σ-mono {zero} _ = ≤-refl
  Σ-mono {suc n} h = +-mono-≤ (h zero) (Σ-mono (λ i → h (suc i)))

  ones : ∀ n → sum {n} (λ _ → 1) ≡ n
  ones zero = refl
  ones (suc n) = cong suc (ones n)

  -- Σ_x [a = x] = 1.
  point : ∀ {N} (a : Fin N) → sum (λ x → [ does (a ≟ x) ]) ≡ 1
  point {N} a = trans (Σ-ext (λ x → trans (cong [_] (does-⇔ sym sym (a ≟ x) (x ≟ a))) (sym (*-identityʳ _)))) (delta a (λ _ → 1))

  -- An injective h : Fin k → Fin N hits each x at most once, and only
  -- where P holds: Σ_g [h g = x] ≤ [P x].
  at-most : ∀ {k N} (h : Fin k → Fin N) → (∀ {g g′} → h g ≡ h g′ → g ≡ g′) → (P : Fin N → Bool) → (∀ g → P (h g) ≡ true) →
    ∀ x → sum (λ g → [ does (h g ≟ x) ]) ≤ [ P x ]
  at-most {k} h inj P hP x with any? (λ g → h g ≟ x)
  ... | yes (g₀ , e) = ≤-reflexive (trans (Σ-ext (λ g → cong [_] (does-⇔ (λ e′ → inj (trans e′ (sym e))) (λ { refl → e }) (h g ≟ x) (g ≟ g₀))))
      (trans (Σ-ext (λ g → cong [_] (does-⇔ sym sym (g ≟ g₀) (g₀ ≟ g)))) (trans (point g₀) (sym (cong [_] (trans (cong P (sym e)) (hP g₀)))))))
  ... | no none = ≤-trans (≤-reflexive (trans (Σ-ext (λ g → cong [_] (dec-false′ (h g ≟ x) (λ e → none (g , e))))) (zeros k))) z≤n
    where
    open import Relation.Nullary.Decidable using () renaming (dec-false to dec-false′)
    zeros : ∀ n → sum {n} (λ _ → [ false ]) ≡ 0
    zeros zero = refl
    zeros (suc n) = zeros n

  -- k ≤ #{x : P x} for an injection into P.
  injection-bound : ∀ {k N} (h : Fin k → Fin N) → (∀ {g g′} → h g ≡ h g′ → g ≡ g′) → (P : Fin N → Bool) → (∀ g → P (h g) ≡ true) →
    k ≤ sum (λ x → [ P x ])
  injection-bound {k} {N} h inj P hP = begin
    k                                                     ≡⟨ sym (ones k) ⟩
    sum {k} (λ _ → 1)                                     ≡⟨ Σ-ext (λ g → sym (point (h g))) ⟩
    sum (λ g → sum (λ x → [ does (h g ≟ x) ]))            ≡⟨ ∑-comm {k} {N} (λ g x → [ does (h g ≟ x) ]) ⟩
    sum (λ x → sum (λ g → [ does (h g ≟ x) ]))            ≤⟨ Σ-mono (at-most h inj P hP) ⟩
    sum (λ x → [ P x ]) ∎
    where open ≤-Reasoning

module _ {k N M : ℕ} (act : Fin k → Fin N → Fin N) (free : ∀ x {g g′} → act g x ≡ act g′ x → g ≡ g′)
  (f : Fin N → Fin M) (constant : ∀ g x → f (act g x) ≡ f x) where

  in-image : Fin M → Bool
  in-image y = does (any? (λ x → f x ≟ y))

  fibre : Fin M → ℕ
  fibre y = sum (λ x → [ does (f x ≟ y) ])

  fibres : sum fibre ≡ N
  fibres = trans (∑-comm {M} {N} (λ y x → [ does (f x ≟ y) ])) (trans (Σ-ext (λ x → point (f x))) (ones N))

  orbit-in-fibre : ∀ y → k * [ in-image y ] ≤ fibre y
  orbit-in-fibre y with any? (λ x → f x ≟ y)
  ... | yes (x₀ , e) = ≤-trans (≤-reflexive (*-identityʳ k))
        (injection-bound (λ g → act g x₀) (free x₀) (λ x → does (f x ≟ y)) (λ g → dec-true′ (f (act g x₀) ≟ y) (trans (constant g x₀) e)))
    where open import Relation.Nullary.Decidable using () renaming (dec-true to dec-true′)
  ... | no _ = ≤-trans (≤-reflexive (*-zeroʳ k)) z≤n

  image-bound : k * sum (λ y → [ in-image y ]) ≤ N
  image-bound = ≤-trans (≤-reflexive (scale M (λ y → [ in-image y ]))) (≤-trans (Σ-mono orbit-in-fibre) (≤-reflexive fibres))
    where
    scale : ∀ n (g : Fin n → ℕ) → k * sum g ≡ sum (λ y → k * g y)
    scale zero g = *-zeroʳ k
    scale (suc n) g = trans (*-distribˡ-+ k (g zero) _) (cong (k * g zero +_) (scale n (λ y → g (suc y))))
