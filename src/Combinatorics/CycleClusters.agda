{-# OPTIONS --safe --without-K #-}
-- Connected-cluster weights of a cycle.
--
-- For the cycle on n = n₂ + 3 vertices (`Combinatorics.CycleArcs`) and a
-- nonnegative submultiplicative q, the cluster weights of
-- `Combinatorics.ClusterRooted` (with the covered-vertex count) satisfy
--   D_s ≤ n·q(s + 1)    for 1 ≤ s < n                    (`D-arc`),
--   D_n ≤ q(n)                                            (`D-full`).
-- A connected set of s < n edges is an arc (`CycleArcs.connected-arc`),
-- covering s + 1 vertices (`arc-cover`), and there are n arcs of each
-- length; the only set of n edges is the whole cycle, covering n vertices.
-- Equality holds (checked on the 4-cycle, `CycleClustersExample`); the
-- upper bounds are what the cluster expansion uses. For a prime n and a
-- nonzero shift h, the shift graph is a single n-cycle, so the same bounds
-- apply after relabelling.
-- Source: HQC seed-free report §4; HQC hypergraph-counting note §1.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Data.Nat.Base using (ℕ; _+_)
module Combinatorics.CycleClusters {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) (n₂ : ℕ)
  (q : ℕ → CommutativeRing.Carrier R)
  (q-nonneg : ∀ k → Ordered._≤_ O (CommutativeRing.0# R) (q k))
  (q-sub : ∀ a b → Ordered._≤_ O (q (a + b)) (CommutativeRing._*_ R (q a) (q b))) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl)
open import Data.Nat.Base as ℕ using (zero; suc; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
import Data.Fin.Base as F
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (does; yes; no)
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Combinatorics.CycleArcs n₂
import Combinatorics.Components as Comp
open Comp V using (conn; size; usize; ιℕ; cover; any-intro; usize-split)
open import Combinatorics.ClusterRooted R O V ℕ._+_ usize usize-split q q-nonneg q-sub using (Dc)
open import Combinatorics.SubsetSums (CommutativeRing.commutativeSemiring R) O using ([_]; ΣV; ΣV-cong; ΣV-mono; ΣV-Σ; _≟V_; point)
open import Algebra.ClusterRecurrence R O using (ι)
open import Algebra.Properties.Monoid.Mult +-monoid using (×-homo-+)

private
  ind-nonneg : ∀ b → 0# ≤ [ b ]
  ind-nonneg true = 0≤1
  ind-nonneg false = ≤-refl

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  sum-nonneg : ∀ {k} {f : Fin k → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum {k} f
  sum-nonneg {zero} h = ≤-refl
  sum-nonneg {suc k} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h F.zero) (sum-nonneg (λ i → h (F.suc i))))

  -- One nonnegative term is at most the sum.
  term-≤ : ∀ {k} (f : Fin k → Carrier) → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ sum {k} f
  term-≤ {suc k} f h F.zero = ≤-trans (≤-reflexive (sym (+-identityʳ _))) (+-mono ≤-refl (sum-nonneg (λ i → h (F.suc i))))
  term-≤ {suc k} f h (F.suc i) = ≤-trans (term-≤ (λ j → f (F.suc j)) (λ j → h (F.suc j)) i)
    (≤-trans (≤-reflexive (sym (+-identityˡ _))) (+-mono (h F.zero) ≤-refl))

  -- Σ_{i < k} x = ι k · x.
  sum-const : ∀ k x → sum {k} (λ _ → x) ≈ ι k * x
  sum-const zero x = sym (zeroˡ x)
  sum-const (suc k) x = trans (+-cong (sym (*-identityˡ x)) (sum-const k x)) (sym (distribʳ x 1# (ι k)))

  ≟V-refl : ∀ (C : Vec Bool n) → does (C ≟V C) PE.≡ true
  ≟V-refl C with C ≟V C
  ... | yes _ = PE.refl
  ... | no ne = Data.Empty.⊥-elim (ne PE.refl)
    where import Data.Empty

-- D_s ≤ n·q(s + 1) for 1 ≤ s < n.
D-arc : ∀ s → 1 ℕ.≤ s → s ℕ.< n → Dc s ≤ ι n * q (suc s)
D-arc s 1≤s s<n = ≤-trans (ΣV-mono pointwise)
  (≤-trans (≤-reflexive (ΣV-Σ (λ C a → [ does (C ≟V arc a s) ] * q (suc s))))
    (≤-reflexive (trans (sum-cong-≋ {n} (λ a → point (arc a s) (λ _ → q (suc s)))) (sum-const n (q (suc s))))))
  where
  target : Vec Bool n → Carrier
  target C = sum {n} (λ a → [ does (C ≟V arc a s) ] * q (suc s))

  target-nonneg : ∀ C → 0# ≤ target C
  target-nonneg C = sum-nonneg {n} (λ a → mul-nonneg (ind-nonneg (does (C ≟V arc a s))) (q-nonneg (suc s)))

  -- Case analysis on the Boolean values, not on the computed tests.
  cases : ∀ C b₁ b₂ → conn C PE.≡ b₁ → (size C ≡ᵇ s) PE.≡ b₂ → [ b₁ ] * ([ b₂ ] * q (usize C)) ≤ target C
  cases C false b₂ _ _ = ≤-trans (≤-reflexive (zeroˡ _)) (target-nonneg C)
  cases C true false _ _ = ≤-trans (≤-reflexive (trans (*-identityˡ _) (zeroˡ _))) (target-nonneg C)
  cases C true true hc hs = on-arc (connected-arc C s hc (NP.≡ᵇ⇒≡ (size C) s (PE.subst Data.Bool.Base.T (PE.sym hs) _)) 1≤s s<n)
    where
    import Data.Bool.Base
    on-arc : (Data.Product.Base.∃ λ a → C PE.≡ arc a s) → 1# * (1# * q (usize C)) ≤ target C
    on-arc (a , PE.refl) = ≤-trans (≤-reflexive (trans (*-identityˡ _) (trans (*-identityˡ _)
        (trans (reflexive (PE.cong q (arc-cover a s 1≤s s<n))) (sym (trans (*-congʳ (reflexive (PE.cong [_] (≟V-refl (arc a s))))) (*-identityˡ _)))))))
      (term-≤ (λ a′ → [ does (arc a s ≟V arc a′ s) ] * q (suc s)) (λ a′ → mul-nonneg (ind-nonneg (does (arc a s ≟V arc a′ s))) (q-nonneg (suc s))) a)
    import Data.Product.Base

  pointwise : ∀ C → [ conn C ] * ([ size C ≡ᵇ s ] * q (usize C)) ≤ target C
  pointwise C = cases C (conn C) (size C ≡ᵇ s) PE.refl PE.refl

-- The whole cycle.
full : Vec Bool n
full = tabulate (λ _ → true)

private
  open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum to Σℕ; sum-cong-≋ to Σℕ-cong)

  ones : ∀ k → Σℕ {k} (λ _ → 1) PE.≡ k
  ones zero = PE.refl
  ones (suc k) = PE.cong suc (ones k)

  ιℕ≤1 : ∀ b → ιℕ b ℕ.≤ 1
  ιℕ≤1 true = ℕ.s≤s ℕ.z≤n
  ιℕ≤1 false = ℕ.z≤n

  -- A 0/1 sum with a zero term is below its length.
  short : ∀ {k} (f : Fin k → ℕ) → (∀ j → f j ℕ.≤ 1) → ∀ i → f i PE.≡ 0 → Σℕ {k} f ℕ.< k
  short {suc k} f h F.zero z = ℕ.s≤s (NP.≤-trans (NP.≤-reflexive (PE.cong (ℕ._+ Σℕ {k} (λ j → f (F.suc j))) z)) (le (λ j → f (F.suc j)) (λ j → h (F.suc j))))
    where
    le : ∀ {k} (g : Fin k → ℕ) → (∀ j → g j ℕ.≤ 1) → Σℕ {k} g ℕ.≤ k
    le {zero} g _ = ℕ.z≤n
    le {suc k} g h = NP.+-mono-≤ (h F.zero) (le (λ j → g (F.suc j)) (λ j → h (F.suc j)))
  short {suc k} f h (F.suc i) z = NP.≤-trans (NP.≤-reflexive (PE.sym (NP.+-suc (f F.zero) (Σℕ {k} (λ j → f (F.suc j)))))) (NP.+-mono-≤ (h F.zero) (short (λ j → f (F.suc j)) (λ j → h (F.suc j)) i z))

  size-full : ∀ C → size C PE.≡ n → C PE.≡ full
  size-full C e = PE.trans (PE.sym (tabulate∘lookup C)) (tabulate-cong at)
    where
    at : ∀ i → lookup C i PE.≡ true
    at i with lookup C i in hi
    ... | true = PE.refl
    ... | false = Data.Empty.⊥-elim (NP.<-irrefl e (short (λ j → ιℕ (lookup C j)) (λ j → ιℕ≤1 (lookup C j)) i (PE.cong ιℕ hi)))
      where import Data.Empty

  cover-full : ∀ v → cover full v PE.≡ true
  cover-full v = any-intro (λ e → lookup full e Data.Bool.Base.∧ V e v) v (cong-true (lookup∘tabulate (λ _ → true) v))
    where
    import Data.Bool.Base
    cong-true : lookup full v PE.≡ true → (lookup full v Data.Bool.Base.∧ V v v) PE.≡ true
    cong-true h rewrite h = self v
      where
      self : ∀ v → V v v PE.≡ true
      self v with v FP.≟ v
      ... | yes _ = PE.refl
      ... | no ne = Data.Empty.⊥-elim (ne PE.refl)
        where import Data.Empty

  usize-full : usize full PE.≡ n
  usize-full = PE.trans (Σℕ-cong {n} (λ v → PE.cong ιℕ (cover-full v))) (ones n)

-- D_n ≤ q(n).
D-full : Dc n ≤ q n
D-full = ≤-trans (ΣV-mono pointwise) (≤-reflexive (point full (λ _ → q n)))
  where
  cases : ∀ C b₁ b₂ → (size C ≡ᵇ n) PE.≡ b₂ → [ b₁ ] * ([ b₂ ] * q (usize C)) ≤ [ does (C ≟V full) ] * q n
  cases C false b₂ _ = ≤-trans (≤-reflexive (zeroˡ _)) (mul-nonneg (ind-nonneg _) (q-nonneg n))
  cases C true false _ = ≤-trans (≤-reflexive (trans (*-identityˡ _) (zeroˡ _))) (mul-nonneg (ind-nonneg _) (q-nonneg n))
  cases C true true hs with size-full C (NP.≡ᵇ⇒≡ (size C) n (PE.subst Data.Bool.Base.T (PE.sym hs) _))
    where import Data.Bool.Base
  ... | PE.refl = ≤-reflexive (trans (*-identityˡ _) (trans (*-identityˡ _) (trans (reflexive (PE.cong q usize-full))
        (sym (trans (*-congʳ (reflexive (PE.cong [_] (≟V-refl full)))) (*-identityˡ _))))))
  pointwise : ∀ C → [ conn C ] * ([ size C ≡ᵇ n ] * q (usize C)) ≤ [ does (C ≟V full) ] * q n
  pointwise C = cases C (conn C) (size C ≡ᵇ n) PE.refl
