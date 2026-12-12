{-# OPTIONS --safe --without-K #-}
-- Undirected rotation maps have symmetric adjacency matrices.
--
-- A rotation map R : V × P → V × P is undirected when R ∘ R = id. Then
-- A(u, v) = #{(w, k) : w = u, R(w, k) lands at v}, and reindexing the sum
-- over V × P by the bijection R swaps the two conditions:
--   A(u, v) = A(v, u)                                       (`symmetric`).
-- Consequently every power Aᵗ is symmetric (`power-symmetric`), so walks
-- from u to w and from w to u are equinumerous.
-- Provenance: TauCeti 9843f4fa61c9aac863f258e8f4542716b8e7bc39,
--   TauCeti/Combinatorics/Expanders/RotationMap/Basic.lean,
--   `TauCeti.isSymm_adjCount` (constructive counterpart over ℕ; the
--   source pairs ports, here the sum over V × P is reindexed by R).
--   `power-symmetric` is a direct consequence not stated in the source.
-- Reference: O. Reingold, S. Vadhan, A. Wigderson, "Entropy waves, the
-- zig-zag graph product, and new constant-degree expanders", Ann. of
-- Math. 155 (2002) (rotation maps).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Graph.RotationSymmetric {n d : ℕ} (R : Fin n × Fin d → Fin n × Fin d)
  (involutive : ∀ x → R (R x) ≡ x) where

open import Data.Nat.Base using (zero; suc; _*_)
open import Data.Nat.Properties using (+-0-commutativeMonoid; *-comm; +-comm)
open import Data.Nat.Base using (_+_)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-remQuot)
open import Data.Fin.Permutation using (permutation)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-cong-≋; sum-permute; ∑-comm)
open import Combinatorics.IndependentDraws Data.Nat.Properties.+-*-commutativeSemiring using (delta)
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring Data.Nat.Properties.+-*-commutativeSemiring) using (*-distribˡ-sum)
open import Counting.Finite using (does-⇔; sum-combine)
open import Counting.FreeOrbits using ([_])
open import Graph.RotationWalkCount R

private
  pair : Fin (n * d) → Fin n × Fin d
  pair = remQuot d

  code : Fin n × Fin d → Fin (n * d)
  code (w , k) = combine w k

  pair-code : ∀ x → pair (code x) ≡ x
  pair-code (w , k) = remQuot-combine w k

  σ : Fin (n * d) → Fin (n * d)
  σ i = code (R (pair i))

  σσ : ∀ i → σ (σ i) ≡ i
  σσ i = trans (cong (λ x → code (R x)) (pair-code (R (pair i))))
    (trans (cong code (involutive (pair i))) (combine-remQuot {n} d i))

  -- Σ over V × P as one sum over Fin (n · d).
  Σ² : (Fin n × Fin d → ℕ) → ℕ
  Σ² g = sum {n * d} (λ i → g (pair i))

  Σ²-split : ∀ g → Σ² g ≡ sum {n} (λ w → sum {d} (λ k → g (w , k)))
  Σ²-split g = trans (sum-combine n d (λ i → g (pair i)))
    (sum-cong-≋ {n} (λ w → sum-cong-≋ {d} (λ k → cong g (remQuot-combine w k))))

  Σ²-R : ∀ g → Σ² g ≡ Σ² (λ x → g (R x))
  Σ²-R g = trans (sum-permute (λ i → g (pair i)) (permutation σ σ σσ σσ))
    (sum-cong-≋ {n * d} (λ i → cong g (pair-code (R (pair i)))))

  -- [u = w]·[R(w,k) lands at v], summed over (w, k).
  edge : Fin n → Fin n → Fin n × Fin d → ℕ
  edge u v x = [ does (proj₁ x ≟ u) ] * [ does (proj₁ (R x) ≟ v) ]

  edge-adjacency : ∀ u v → Σ² (edge u v) ≡ adjacency u v
  edge-adjacency u v = trans (Σ²-split (edge u v))
    (trans (sum-cong-≋ {n} (λ w → *-distribˡ-sum′ w))
      (delta u (λ w → sum {d} (λ k → [ does (proj₁ (R (w , k)) ≟ v) ]))))
    where
    *-distribˡ-sum′ : ∀ w → sum {d} (λ k → edge u v (w , k)) ≡ [ does (w ≟ u) ] * sum {d} (λ k → [ does (proj₁ (R (w , k)) ≟ v) ])
    *-distribˡ-sum′ w = sym (*-distribˡ-sum [ does (w ≟ u) ] (λ k → [ does (proj₁ (R (w , k)) ≟ v) ]))

  flip : ∀ u v x → edge u v (R x) ≡ edge v u x
  flip u v x = trans (cong (λ y → [ does (proj₁ (R x) ≟ u) ] * [ does (proj₁ y ≟ v) ]) (involutive x))
    (*-comm [ does (proj₁ (R x) ≟ u) ] _)

symmetric : ∀ u v → adjacency u v ≡ adjacency v u
symmetric u v = begin
  adjacency u v              ≡⟨ sym (edge-adjacency u v) ⟩
  Σ² (edge u v)              ≡⟨ Σ²-R (edge u v) ⟩
  Σ² (λ x → edge u v (R x))  ≡⟨ sum-cong-≋ {n * d} (λ i → flip u v (pair i)) ⟩
  Σ² (edge v u)              ≡⟨ edge-adjacency v u ⟩
  adjacency v u ∎
  where open ≡-Reasoning

private
  power-one : ∀ u v → adjacency-power 1 u v ≡ adjacency u v
  power-one u v = trans (sum-cong-≋ {n} (λ x → *-comm (adjacency u x) [ does (x ≟ v) ])) (delta v (adjacency u))

power-symmetric : ∀ t u w → adjacency-power t u w ≡ adjacency-power t w u
power-symmetric zero u w = cong [_] (does-⇔ sym sym (u ≟ w) (w ≟ u))
power-symmetric (suc t) u w = begin
  sum (λ v → adjacency u v * adjacency-power t v w)
    ≡⟨ sum-cong-≋ {n} (λ v → trans (cong₂ _*_ (symmetric u v) (power-symmetric t v w)) (*-comm (adjacency v u) _)) ⟩
  sum (λ v → adjacency-power t w v * adjacency v u)
    ≡⟨ sum-cong-≋ {n} (λ v → cong (adjacency-power t w v *_) (sym (power-one v u))) ⟩
  sum (λ v → adjacency-power t w v * adjacency-power 1 v u)
    ≡⟨ sym (power-+ t 1 w u) ⟩
  adjacency-power (t + 1) w u
    ≡⟨ cong (λ s → adjacency-power s w u) (+-comm t 1) ⟩
  adjacency-power (suc t) w u ∎
  where open ≡-Reasoning

-- Columns of Aᵗ also sum to dᵗ, so Σ_{u,w} Aᵗ(u, w) = n·dᵗ: an undirected
-- d-regular graph has n·dᵗ walks of length t (`column-sum`, `total-walks`).
column-sum : ∀ t w → sum (λ u → adjacency-power t u w) ≡ Data.Nat.Base._^_ d t
column-sum t w = trans (sum-cong-≋ (λ u → power-symmetric t u w)) (power-row t w)
  where import Data.Nat.Base

total-walks : ∀ t → sum (λ u → sum (adjacency-power t u)) ≡ n * Data.Nat.Base._^_ d t
total-walks t = trans (sum-cong-≋ (λ u → power-row t u)) (const-sum n)
  where
  import Data.Nat.Base
  const-sum : ∀ m → sum {m} (λ _ → Data.Nat.Base._^_ d t) ≡ m * Data.Nat.Base._^_ d t
  const-sum zero = refl
  const-sum (suc m) = cong (Data.Nat.Base._^_ d t +_) (const-sum m)
