{-# OPTIONS --safe --without-K #-}
-- Natural-number arithmetic for the descent step in `NumberTheory.GoldenDescent`:
-- 5v⁴ ≤ 16q and v > 0 give v² < 5vq (`decrease` of `GoldenFive.lean`, FLT Short
-- project; we have not compiled the Lean file).
module NumberTheory.GoldenDescentLemmas where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong)

-- k ≤ k⁴ for k > 0.
k≤k⁴ : ∀ k → 0 < k → k ≤ (k * k) * (k * k)
k≤k⁴ (suc j) _ = NP.≤-trans (NP.m≤m*n (suc j) (suc j * (suc j * suc j))) (NP.≤-reflexive (eq (suc j)))
  where
  eq : ∀ k → k * (k * (k * k)) ≡ (k * k) * (k * k)
  eq = solve-∀

-- 5k ≤ 16m and k > 0 give k < 5m.
lt5 : ∀ k m → 0 < m → 5 * k ≤ 16 * m → k < 5 * m
lt5 k (suc m′) _ h = NP.*-cancelˡ-≤ 5 (NP.≤-trans (NP.≤-reflexive (e1 k))
  (NP.≤-trans (NP.+-mono-≤ h (NP.≤-refl {5})) (NP.≤-trans (NP.m≤m+n _ (9 * m′ + 4)) (NP.≤-reflexive (e2 m′)))))
  where
  e1 : ∀ k → 5 * suc k ≡ 5 * k + 5
  e1 = solve-∀
  e2 : ∀ m → (16 * suc m + 5) + (9 * m + 4) ≡ 5 * (5 * suc m)
  e2 = solve-∀

pos-from : ∀ k m → 0 < k → 5 * k ≤ 16 * m → 0 < m
pos-from (suc j) zero _ ()
pos-from (suc j) (suc m) _ _ = s≤s z≤n

-- The decrease: 5v⁴ ≤ 16q and v > 0 give v² < 5vq.
decrease-ℕ : ∀ k m → 0 < k → 5 * ((k * k) * (k * k)) ≤ 16 * m → k * k < (5 * k) * m
decrease-ℕ k m k>0 b = NP.≤-trans (NP.*-monoʳ-< k {{ℕ.>-nonZero k>0}} (NP.n<1+n k))
  (NP.≤-trans (NP.*-monoʳ-≤ k (lt5 k m (pos-from k m k>0 h5) h5)) (NP.≤-reflexive (e k m)))
  where
  h5 : 5 * k ≤ 16 * m
  h5 = NP.≤-trans (NP.*-monoʳ-≤ 5 (k≤k⁴ k k>0)) b
  e : ∀ k m → k * (5 * m) ≡ (5 * k) * m
  e = solve-∀
