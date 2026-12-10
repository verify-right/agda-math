{-# OPTIONS --safe --without-K #-}
-- Path hypergraph on vertices {0, 1, 2} with edges {0, 1} and {1, 2};
-- independent vertex inclusion with probability 1/2, q(k) = 2⁻ᵏ.
-- S₁ = 1/2, S₂ = 1/8, D₁ = 1/2, D₂ = 1/8, and the rooted inequality at
-- j = 2 reads 2·(1/8) ≤ 1·D₁·S₁ + 2·D₂·S₀ = 1/2 (`S₁`, `S₂`, `D₁`, `D₂`, `instance-2`).
module Combinatorics.ClusterRootedExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _/_; _*_; _≤_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Probability.Rational using (ordered)

V : Fin 2 → Fin 3 → Bool
V 0F 2F = false
V 0F _ = true
V 1F 0F = false
V 1F _ = true

q : ℕ → ℚ
q zero = 1ℚ
q (suc k) = ½ * q k

q-nonneg : ∀ k → 0ℚ ≤ q k
q-nonneg zero = QP.nonNegative⁻¹ 1ℚ
q-nonneg (suc k) = QP.≤-trans (QP.≤-reflexive (Relation.Binary.PropositionalEquality.sym (QP.*-zeroʳ ½))) (QP.*-monoˡ-≤-nonNeg ½ (q-nonneg k))
  where import Relation.Binary.PropositionalEquality

q-mult : ∀ a b → q (a ℕ.+ b) ≡ q a * q b
q-mult zero b = Relation.Binary.PropositionalEquality.sym (QP.*-identityˡ (q b))
  where import Relation.Binary.PropositionalEquality
q-mult (suc a) b = trans (cong (½ *_) (q-mult a b)) (Relation.Binary.PropositionalEquality.sym (QP.*-assoc ½ (q a) (q b)))
  where import Relation.Binary.PropositionalEquality

import Combinatorics.Components
import Data.Nat.Base
open import Combinatorics.ClusterRooted QP.+-*-commutativeRing ordered V Data.Nat.Base._+_ (Combinatorics.Components.usize V) (Combinatorics.Components.usize-split V) q q-nonneg (λ a b → QP.≤-reflexive (q-mult a b))
open import Algebra.ClusterRecurrence QP.+-*-commutativeRing ordered using (ι; cluster)

S₁ : S 1 ≡ ½
S₁ = refl

S₂ : S 2 ≡ + 1 / 8
S₂ = refl

D₁ : Dc 1 ≡ ½
D₁ = refl

D₂ : Dc 2 ≡ + 1 / 8
D₂ = refl

instance-2 : ι 2 * S 2 ≤ cluster Dc S 2
instance-2 = rooted 2
