{-# OPTIONS --safe --without-K #-}
-- Coloured covered-vertex counts and product weights for the cluster bound.
--
-- Vertices carry colours col : Fin n → Fin r (independently sampled colour
-- classes, e.g. several fixed-weight supports). For an edge set E let
-- cwt E ∈ ℕʳ count the covered vertices of each colour (`cwt`). It splits
-- over a component and the rest, cwt E = cwt C ⊕ cwt D with ⊕ the
-- componentwise sum (`cwt-split`, from `Combinatorics.Components.cover-split`).
-- For per-colour weights q_c ≥ 0 with q_c(a + b) ≤ q_c(a)·q_c(b), the
-- product Q(k) = Π_c q_c(k_c) is nonnegative and submultiplicative for ⊕
-- (`Q-nonneg`, `Q-sub`). So `Combinatorics.ClusterRooted` applies with
-- weight cwt and q = Q: for independent colour classes the inclusion
-- probability of a vertex set is the product of the colourwise ones.
-- Colour tests reuse agda-probability `Probability.Colours.same`.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
module Combinatorics.ColouredUnion {n m r : ℕ} (V : Fin m → Fin n → Bool) (col : Fin n → Fin r) where

open import Data.Nat.Base using (zero; suc; _+_)
import Data.Nat.Properties as NP
import Data.Fin.Base as F
open import Data.Bool.Base using (_∧_)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong; cong₂)
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum to Σℕ; sum-cong-≋ to Σℕ-cong; ∑-distrib-+ to Σℕ-+)
open import Probability.Colours using (same)
open import Combinatorics.Components V

-- Covered vertices of colour c.
colour-count : Vec Bool m → Fin r → ℕ
colour-count E c = Σℕ {n} (λ v → ιℕ (same (col v) c ∧ cover E v))

cwt : Vec Bool m → Vec ℕ r
cwt E = tabulate (colour-count E)

_⊕_ : Vec ℕ r → Vec ℕ r → Vec ℕ r
a ⊕ b = tabulate (λ c → lookup a c + lookup b c)

cwt-split : ∀ E e → cwt E ≡ cwt (comp E e) ⊕ cwt (rest E e)
cwt-split E e = tabulate-cong (λ c → trans
  (trans (Σℕ-cong {n} (λ v → cover-split E e (same (col v) c) v))
    (Σℕ-+ {n} (λ v → ιℕ (same (col v) c ∧ cover (comp E e) v)) (λ v → ιℕ (same (col v) c ∧ cover (rest E e) v))))
  (sym (cong₂ _+_ (lookup∘tabulate (colour-count (comp E e)) c) (lookup∘tabulate (colour-count (rest E e)) c))))

------------------------------------------------------------------------
-- Products of per-colour weights.

open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)

module Product {c ℓ ℓ′} (R : CommutativeRing c ℓ) (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where
  open CommutativeRing R hiding (zero; trans; sym; _+_)
  open CommutativeRing R using () renaming (trans to ≈-trans; sym to ≈-sym)
  open Ordered O

  prodq : ∀ {k} → (Fin k → ℕ → Carrier) → (Fin k → ℕ) → Carrier
  prodq {zero} qs a = 1#
  prodq {suc k} qs a = qs F.zero (a F.zero) * prodq (λ i → qs (F.suc i)) (λ i → a (F.suc i))

  prodq-cong : ∀ {k} (qs : Fin k → ℕ → Carrier) {a b : Fin k → ℕ} → (∀ i → a i ≡ b i) → prodq qs a ≈ prodq qs b
  prodq-cong {zero} qs h = CommutativeRing.refl R
  prodq-cong {suc k} qs h = *-cong (reflexive (cong (qs F.zero) (h F.zero))) (prodq-cong (λ i → qs (F.suc i)) (λ i → h (F.suc i)))

  private
    mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
    mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (≈-sym (zeroʳ x))) (*-mono-nonneg hx hy)

    -- x ≤ x′, y ≤ y′, 0 ≤ x, 0 ≤ y′ ⇒ x·y ≤ x′·y′.
    *-mono : ∀ {x x′ y y′} → 0# ≤ x → 0# ≤ y′ → x ≤ x′ → y ≤ y′ → x * y ≤ x′ * y′
    *-mono {x} {x′} {y} {y′} hx hy′ le₁ le₂ = ≤-trans (*-mono-nonneg hx le₂)
      (≤-trans (≤-reflexive (*-comm x y′)) (≤-trans (*-mono-nonneg hy′ le₁) (≤-reflexive (*-comm y′ x′))))

  prodq-nonneg : ∀ {k} (qs : Fin k → ℕ → Carrier) → (∀ i t → 0# ≤ qs i t) → ∀ a → 0# ≤ prodq qs a
  prodq-nonneg {zero} qs nn a = 0≤1
  prodq-nonneg {suc k} qs nn a = mul-nonneg (nn F.zero _) (prodq-nonneg (λ i → qs (F.suc i)) (λ i → nn (F.suc i)) _)

  prodq-sub : ∀ {k} (qs : Fin k → ℕ → Carrier) → (∀ i t → 0# ≤ qs i t) → (∀ i a b → qs i (a + b) ≤ qs i a * qs i b) →
    ∀ a b → prodq qs (λ i → a i + b i) ≤ prodq qs a * prodq qs b
  prodq-sub {zero} qs nn sub a b = ≤-reflexive (≈-sym (*-identityˡ 1#))
  prodq-sub {suc k} qs nn sub a b = ≤-trans
    (*-mono (nn F.zero _) (mul-nonneg (prodq-nonneg qs′ nn′ a′) (prodq-nonneg qs′ nn′ b′)) (sub F.zero (a F.zero) (b F.zero)) (prodq-sub qs′ nn′ (λ i → sub (F.suc i)) a′ b′))
    (≤-reflexive (arrange (qs F.zero (a F.zero)) (qs F.zero (b F.zero)) (prodq qs′ a′) (prodq qs′ b′)))
    where
    qs′ = λ i → qs (F.suc i)
    nn′ = λ i → nn (F.suc i)
    a′ = λ i → a (F.suc i)
    b′ = λ i → b (F.suc i)
    open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
    arrange : ∀ x y u v → x * y * (u * v) ≈ x * u * (y * v)
    arrange x y u v = solve 4 (λ x y u v → x :* y :* (u :* v) := x :* u :* (y :* v)) refl x y u v

  -- Weight of a colour-count vector: Q(k) = Π_c q_c(k_c).
  module _ (qs : Fin r → ℕ → Carrier) (qs-nonneg : ∀ i t → 0# ≤ qs i t)
    (qs-sub : ∀ i a b → qs i (a + b) ≤ qs i a * qs i b) where

    Q : Vec ℕ r → Carrier
    Q a = prodq qs (lookup a)

    Q-nonneg : ∀ a → 0# ≤ Q a
    Q-nonneg a = prodq-nonneg qs qs-nonneg (lookup a)

    Q-sub : ∀ a b → Q (a ⊕ b) ≤ Q a * Q b
    Q-sub a b = ≤-trans (≤-reflexive (prodq-cong qs (lookup∘tabulate (λ c → lookup a c + lookup b c))))
      (prodq-sub qs qs-nonneg qs-sub (lookup a) (lookup b))
