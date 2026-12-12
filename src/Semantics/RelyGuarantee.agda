------------------------------------------------------------------------
-- Rely–guarantee reasoning for interleaved threads
--
-- Threads i ∈ {1, 2} act on a shared state by step relations Stepᵢ.
-- Thread i has an assertion Pᵢ, a guarantee Gᵢ and a rely Rᵢ with
--
--   * own steps keep Pᵢ and satisfy the guarantee:
--       Pᵢ s → Stepᵢ s s′ → Pᵢ s′ × Gᵢ s s′,
--   * Pᵢ is stable under the rely:  Pᵢ s → Rᵢ s s′ → Pᵢ s′,
--   * each guarantee is within the other's rely: G₁ ⊆ R₂, G₂ ⊆ R₁.
--
-- Then P₁ ∧ P₂ holds along every interleaving (`interleaving`).  Each
-- thread is verified once against its rely, independently of how the
-- other thread is scheduled.
--
-- Reference: C. B. Jones, "Tentative steps toward a development method
-- for interfering programs", ACM TOPLAS 5(4), 1983,
-- doi:10.1145/69575.69577 (rely and guarantee conditions); S. Owicki and
-- D. Gries, "An axiomatic proof technique for parallel programs I",
-- Acta Informatica 6, 1976 (interference freedom).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Semantics.RelyGuarantee where

open import Level using (Level; _⊔_; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Unary using (Pred)
open import Relation.Binary.Core using (Rel)

data Thread : Set where one two : Thread

module _ {s r} {S : Set s} (Step : Thread → Rel S r) where

  -- Execute a schedule: a list of thread choices.
  data Run : List Thread → S → S → Set (s ⊔ r) where
    done : ∀ {x} → Run [] x x
    step : ∀ {i is x y z} → Step i x y → Run is y z → Run (i ∷ is) x z


module RG {s r p g} {S : Set s} (Step : Thread → Rel S r)
  (P : Thread → Pred S p) (G R : Thread → Rel S g)
  (own : ∀ i {x y} → P i x → Step i x y → P i y × G i x y)
  (stable : ∀ i {x y} → P i x → R i x y → P i y)
  (one⊆two : ∀ {x y} → G one x y → R two x y)
  (two⊆one : ∀ {x y} → G two x y → R one x y) where

  Both : Pred S p
  Both x = P one x × P two x

  preserve : ∀ i {x y} → Both x → Step i x y → Both y
  preserve one (p₁ , p₂) st = let (p₁′ , g) = own one p₁ st in p₁′ , stable two p₂ (one⊆two g)
  preserve two (p₁ , p₂) st = let (p₂′ , g) = own two p₂ st in stable one p₁ (two⊆one g) , p₂′

  interleaving : ∀ {is x y} → Both x → Run Step is x y → Both y
  interleaving b done = b
  interleaving b (step st r) = interleaving (preserve _ b st) r
