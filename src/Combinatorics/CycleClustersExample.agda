{-# OPTIONS --safe --without-K #-}
-- The 4-cycle (edges {i, i+1 mod 4}) with q(k) = 2⁻ᵏ: the connected-cluster
-- weights are D_s = n·q(s+1) for 1 ≤ s < n and D_n = q(n), here
-- D₁ = 4/4 = 1, D₂ = 4/8 = 1/2, D₃ = 4/16 = 1/4, D₄ = 1/16 (`D₁` … `D₄`),
-- computed from the definition (connected sets via reachability).
module Combinatorics.CycleClustersExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _/_; _*_; _≤_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Probability.Rational using (ordered)
import Combinatorics.Components
import Data.Nat.Base

V : Fin 4 → Fin 4 → Bool
V 0F 0F = true
V 0F 1F = true
V 1F 1F = true
V 1F 2F = true
V 2F 2F = true
V 2F 3F = true
V 3F 3F = true
V 3F 0F = true
V _ _ = false

q : ℕ → ℚ
q zero = 1ℚ
q (suc k) = ½ * q k

q-nonneg : ∀ k → 0ℚ ≤ q k
q-nonneg zero = QP.nonNegative⁻¹ 1ℚ
q-nonneg (suc k) = QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroʳ ½))) (QP.*-monoˡ-≤-nonNeg ½ (q-nonneg k))

q-mult : ∀ a b → q (a ℕ.+ b) ≡ q a * q b
q-mult zero b = sym (QP.*-identityˡ (q b))
q-mult (suc a) b = trans (cong (½ *_) (q-mult a b)) (sym (QP.*-assoc ½ (q a) (q b)))

open import Combinatorics.ClusterRooted QP.+-*-commutativeRing ordered V Data.Nat.Base._+_
  (Combinatorics.Components.usize V) (Combinatorics.Components.usize-split V) q q-nonneg (λ a b → QP.≤-reflexive (q-mult a b))

D₁ : Dc 1 ≡ 1ℚ
D₁ = refl

D₂ : Dc 2 ≡ ½
D₂ = refl

D₃ : Dc 3 ≡ + 1 / 4
D₃ = refl

D₄ : Dc 4 ≡ + 1 / 16
D₄ = refl
