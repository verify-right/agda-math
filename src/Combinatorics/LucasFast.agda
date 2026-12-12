------------------------------------------------------------------------
-- Fast doubling for Lucas sequences, refined from the recurrence
--
-- `fast` evaluates (U_n, U_{n+1}) by recursion on the binary
-- representation of n (standard library ℕᵇ), using the doubling
-- formulas of Combinatorics.LucasSequence: one recursive call per
-- binary digit, i.e. O(log n) ring operations, instead of n steps of
-- the defining recurrence.  `fast-correct` proves that it agrees with
-- the specification U.  This is a spec-to-implementation refinement:
-- the efficient program is derived from proved algebraic identities.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Combinatorics.LucasFast {c ℓ} (R : CommutativeRing c ℓ)
  (a b : CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Binary.Base using (ℕᵇ; zero; 2[1+_]; 1+[2_]; toℕ)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Combinatorics.LucasSequence R a b using (U; doubling-odd; doubling-even)

fast : ℕᵇ → Carrier × Carrier
fast zero = 0# , 1#
fast 1+[2 x ] =
  let (u , v) = fast x
      w = a * v + b * u
  in v * v + b * (u * u) , v * (w + b * u)
fast 2[1+ x ] =
  let (u , v) = fast x
      w = a * v + b * u
  in v * (w + b * u) , w * w + b * (v * v)

private
  odd-index : ∀ m → suc (2 ℕ.* m) ≡ m ℕ.+ m ℕ.+ 1
  odd-index = solve-∀
  odd-next : ∀ m → suc (suc (2 ℕ.* m)) ≡ suc m ℕ.+ m ℕ.+ 1
  odd-next = solve-∀
  even-index : ∀ m → 2 ℕ.* suc m ≡ suc m ℕ.+ m ℕ.+ 1
  even-index = solve-∀
  even-next : ∀ m → suc (2 ℕ.* suc m) ≡ suc m ℕ.+ suc m ℕ.+ 1
  even-next = solve-∀

  U≡ : ∀ {i j} → i ≡ j → U i ≈ U j
  U≡ P.refl = refl

fast-correct : ∀ x → proj₁ (fast x) ≈ U (toℕ x) × proj₂ (fast x) ≈ U (suc (toℕ x))
fast-correct zero = refl , refl
fast-correct 1+[2 x ] =
  trans (+-cong (*-cong pv pv) (*-cong refl (*-cong pu pu)))
        (trans (sym (doubling-odd m)) (U≡ (P.sym (odd-index m)))) ,
  trans (*-cong pv (+-cong (+-cong (*-cong refl pv) (*-cong refl pu)) (*-cong refl pu)))
        (trans (sym (doubling-even m)) (U≡ (P.sym (odd-next m))))
  where
  m = toℕ x
  pu = proj₁ (fast-correct x)
  pv = proj₂ (fast-correct x)
fast-correct 2[1+ x ] =
  trans (*-cong pv (+-cong (+-cong (*-cong refl pv) (*-cong refl pu)) (*-cong refl pu)))
        (trans (sym (doubling-even m)) (U≡ (P.sym (even-index m)))) ,
  trans (+-cong (*-cong pw pw) (*-cong refl (*-cong pv pv)))
        (trans (sym (doubling-odd (suc m))) (U≡ (P.sym (even-next m))))
  where
  m = toℕ x
  pu = proj₁ (fast-correct x)
  pv = proj₂ (fast-correct x)
  pw : a * proj₂ (fast x) + b * proj₁ (fast x) ≈ U (suc (suc m))
  pw = +-cong (*-cong refl pv) (*-cong refl pu)
