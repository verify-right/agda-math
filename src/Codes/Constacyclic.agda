{-# OPTIONS --safe --without-K #-}
-- Constacyclic shifts preserve the dot product up to inverse constants.
--
-- The right c-constacyclic shift of (v₀, …, v_n) is (v_n·c, v₀, …, v_{n−1})
-- (`shift`). For constants with c·d = 1,
--   ⟨shift c u, shift d v⟩ = ⟨u, v⟩                       (`dot-shift`),
-- so the dual of a c-constacyclic code is d-constacyclic. For c = −1
-- the shift is multiplication by X modulo X^(n+1) + 1.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/ConstacyclicDuality.lean,
--   `TauCeti.dotProduct_constacyclicShift_inv` (stated for a unit c and
--   c⁻¹; here for any c, d with c·d = 1 in a commutative semiring).
open import Algebra.Bundles using (CommutativeSemiring)
module Codes.Constacyclic {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc; fromℕ; inject₁)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)

Vector : ℕ → Set c
Vector n = Fin n → Carrier

shift : ∀ {n} → Carrier → Vector (suc n) → Vector (suc n)
shift {n} c v zero = v (fromℕ n) * c
shift c v (suc i) = v (inject₁ i)

dot : ∀ {n} → Vector n → Vector n → Carrier
dot u v = sum (λ i → u i * v i)

-- A sum over Fin (suc n) is the sum of the first n terms plus the last.
sum-last : ∀ {n} (f : Vector (suc n)) → sum f ≈ sum (λ i → f (inject₁ i)) + f (fromℕ n)
sum-last {ℕ.zero} f = trans (+-identityʳ _) (sym (+-identityˡ _))
sum-last {suc n} f = trans (+-cong refl (sum-last (λ i → f (suc i)))) (sym (+-assoc _ _ _))

dot-shift : ∀ {n} (c d : Carrier) → c * d ≈ 1# → (u v : Vector (suc n)) →
  dot (shift c u) (shift d v) ≈ dot u v
dot-shift {n} c d cd u v = begin
  (u (fromℕ n) * c) * (v (fromℕ n) * d) + sum (λ i → u (inject₁ i) * v (inject₁ i))
    ≈⟨ +-cong corner refl ⟩
  u (fromℕ n) * v (fromℕ n) + sum (λ i → u (inject₁ i) * v (inject₁ i))
    ≈⟨ +-comm _ _ ⟩
  sum (λ i → u (inject₁ i) * v (inject₁ i)) + u (fromℕ n) * v (fromℕ n)
    ≈⟨ sum-last (λ i → u i * v i) ⟨
  dot u v  ∎
  where
  corner : (u (fromℕ n) * c) * (v (fromℕ n) * d) ≈ u (fromℕ n) * v (fromℕ n)
  corner = begin
    (u (fromℕ n) * c) * (v (fromℕ n) * d)  ≈⟨ *-assoc _ _ _ ⟩
    u (fromℕ n) * (c * (v (fromℕ n) * d))  ≈⟨ *-cong refl (*-cong refl (*-comm _ _)) ⟩
    u (fromℕ n) * (c * (d * v (fromℕ n)))  ≈⟨ *-cong refl (*-assoc _ _ _) ⟨
    u (fromℕ n) * ((c * d) * v (fromℕ n))  ≈⟨ *-cong refl (*-cong cd refl) ⟩
    u (fromℕ n) * (1# * v (fromℕ n))       ≈⟨ *-cong refl (*-identityˡ _) ⟩
    u (fromℕ n) * v (fromℕ n)              ∎
