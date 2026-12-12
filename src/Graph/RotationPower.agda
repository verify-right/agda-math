{-# OPTIONS --safe --without-K #-}
-- Powers of a rotation map: walks of t steps.
--
-- `walk R v ks` follows the outgoing ports ks from v and records the
-- arrival port of each step. The power Rᵗ maps (v, ks) to the endpoint and
-- the arrival ports in reverse order (`power`). If R is an involution, so
-- is its power (`power-involutive`): walking back along the reversed
-- arrival ports retraces the walk. Ports are lists; `power` preserves
-- length (`power-length`), so it restricts to walks of length t.
-- Provenance: TauCeti 9843f4fa61c9aac863f258e8f4542716b8e7bc39,
--   TauCeti/Combinatorics/Expanders/RotationMap/Power.lean,
--   `TauCeti.rotationPower`, `rotationPower_involutive` (port; lists with
--   a separate length lemma instead of Fin t → P).
-- Reference: Reingold–Vadhan–Wigderson (2002), Definition 2.3 (graph powers).
module Graph.RotationPower where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_; reverse; length; [_])
open import Data.List.Properties using (unfold-reverse; length-reverse; reverse-involutive)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Graph.RotationMap using (Involutive)

module _ {v p} {V : Set v} {P : Set p} (R : V × P → V × P) where

  walk : V → List P → V × List P
  walk u [] = u , []
  walk u (k ∷ ks) = proj₁ (walk (proj₁ (R (u , k))) ks) , proj₂ (R (u , k)) ∷ proj₂ (walk (proj₁ (R (u , k))) ks)

  power : V × List P → V × List P
  power (u , ks) = proj₁ (walk u ks) , reverse (proj₂ (walk u ks))

  -- A walk along xs ++ ys is the walk along xs followed by the walk along ys.
  walk-++ : ∀ u xs ys → walk u (xs ++ ys) ≡
    (proj₁ (walk (proj₁ (walk u xs)) ys) , proj₂ (walk u xs) ++ proj₂ (walk (proj₁ (walk u xs)) ys))
  walk-++ u [] ys = refl
  walk-++ u (k ∷ xs) ys rewrite walk-++ (proj₁ (R (u , k))) xs ys = refl

  walk-length : ∀ u ks → length (proj₂ (walk u ks)) ≡ length ks
  walk-length u [] = refl
  walk-length u (k ∷ ks) = cong suc′ (walk-length _ ks)
    where
    open import Data.Nat.Base using () renaming (suc to suc′)

  power-length : ∀ x → length (proj₂ (power x)) ≡ length (proj₂ x)
  power-length (u , ks) = trans (length-reverse (proj₂ (walk u ks))) (walk-length u ks)

  module _ (involutive : Involutive R) where

    -- Walking back from the endpoint along the reversed arrivals returns
    -- to u, with arrivals ks reversed.
    retrace : ∀ u ks → walk (proj₁ (walk u ks)) (reverse (proj₂ (walk u ks))) ≡ (u , reverse ks)
    retrace u [] = refl
    retrace u (k ∷ ks) = begin
      walk e (reverse (j ∷ js)) ≡⟨ cong (walk e) (unfold-reverse j js) ⟩
      walk e (reverse js ++ [ j ]) ≡⟨ walk-++ e (reverse js) [ j ] ⟩
      _ ≡⟨ cong (λ x → proj₁ (walk (proj₁ x) [ j ]) , proj₂ x ++ proj₂ (walk (proj₁ x) [ j ])) (retrace w ks) ⟩
      proj₁ (R (w , j)) , reverse ks ++ (proj₂ (R (w , j)) ∷ []) ≡⟨ cong (λ x → proj₁ x , reverse ks ++ [ proj₂ x ]) (involutive (u , k)) ⟩
      u , reverse ks ++ [ k ] ≡⟨ cong (u ,_) (sym (unfold-reverse k ks)) ⟩
      u , reverse (k ∷ ks) ∎
      where
      open ≡-Reasoning
      w = proj₁ (R (u , k))
      j = proj₂ (R (u , k))
      e = proj₁ (walk w ks)
      js = proj₂ (walk w ks)

    power-involutive : Involutive power
    power-involutive (u , ks) = trans (cong (λ x → proj₁ x , reverse (proj₂ x)) (retrace u ks)) (cong (u ,_) (reverse-involutive ks))
