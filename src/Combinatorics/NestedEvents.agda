{-# OPTIONS --safe --without-K #-}
-- Disjoint selections from nested events.
--
-- Fix events per index a < n: Aₐ and Bₐ with Bₐ ⇒ Aₐ (`Nested`); u = #A,
-- v = #B. The pairs (I, J) of disjoint index sets with |I| = i, I ⊆ A,
-- |J| = j, J ⊆ B are counted as assignments τ ∈ {0, 1, 2}ⁿ (1: in I,
-- 2: in J). Their number is C(v, j)·C(u − j, i) (`selections`): choose J
-- among the v indices of B, then I among the other u − j indices of A.
-- Taking expectations of this pointwise identity (weights are summed over
-- outcomes, no independence) gives the mixed factorial moment
--   E[1_G C(v, j) C(u − j, i)] = Σ_{I ∩ J = ∅, |I| = i, |J| = j} P(G ∩ A_I ∩ B_J).
-- Proof: induction on n through the head coordinate (`count-cons`) and
-- Pascal's rule; when Bₐ holds the new index may go to I, to J or
-- nowhere.
-- Related: agda-probability `Probability.FactorialMoments.choose-count`
--   (one event family).
module Combinatorics.NestedEvents where

open import Data.Nat.Base
open import Data.Nat.Properties using (+-assoc; +-comm; *-distribˡ-+; *-distribʳ-+; *-zeroʳ; *-zeroˡ; +-identityʳ; ≤-pred; <-trans; n<1+n)
open import Data.Bool.Base using (Bool; true; false; _∧_; T)
open import Data.Bool.Properties using (T?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality
open import Counting.Finite using (vectors; count; count-cons; indicator)
open import Boolean.SymmetricWeight using (choose)

Events : ℕ → Set
Events n = Vec (Bool × Bool) n

-- Bₐ ⇒ Aₐ for every index.
data Nested : ∀ {n} → Events n → Set where
  [] : Nested []
  none : ∀ {n} {ps : Events n} → Nested ps → Nested ((false , false) ∷ ps)
  only-A : ∀ {n} {ps : Events n} → Nested ps → Nested ((true , false) ∷ ps)
  both : ∀ {n} {ps : Events n} → Nested ps → Nested ((true , true) ∷ ps)

u v : ∀ {n} → Events n → ℕ
u [] = 0
u ((A , _) ∷ ps) = indicator A + u ps
v [] = 0
v ((_ , B) ∷ ps) = indicator B + v ps

-- τ is a selection (I, J) of sizes (i, j) respecting the events.
admissible : ∀ {n} → Events n → Vec (Fin 3) n → ℕ → ℕ → Bool
admissible [] [] zero zero = true
admissible [] [] _ _ = false
admissible (_ ∷ ps) (zero ∷ τ) i j = admissible ps τ i j
admissible (_ ∷ ps) (suc zero ∷ τ) zero j = false
admissible ((A , _) ∷ ps) (suc zero ∷ τ) (suc i) j = A ∧ admissible ps τ i j
admissible (_ ∷ ps) (suc (suc zero) ∷ τ) i zero = false
admissible ((_ , B) ∷ ps) (suc (suc zero) ∷ τ) i (suc j) = B ∧ admissible ps τ i j

S : ∀ {n} → Events n → ℕ → ℕ → ℕ
S {n} ps i j = count (vectors 3 n) (λ τ → T? (admissible ps τ i j))

------------------------------------------------------------------------
-- Counting

open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Properties using (m∸n≤m; ≤-trans; +-∸-assoc; ≤-refl; m≤n⇒m≤1+n; ≰⇒>; _≤?_)
open import Relation.Nullary using (yes; no)
import Relation.Nullary

private
  nothing : ∀ n → count (vectors 3 n) (λ _ → T? false) ≡ 0
  nothing zero = refl
  nothing (suc n) = trans (count-cons 3 n (λ _ → T? false)) (cong (λ x → x + (x + (x + 0))) (nothing n))

  choose-above : ∀ n k → n < k → choose n k ≡ 0
  choose-above zero (suc k) _ = refl
  choose-above (suc n) (suc k) (s≤s n<k) = cong₂ _+_ (choose-above n k n<k) (choose-above n (suc k) (m≤n⇒m≤1+n n<k))

  nested-≤ : ∀ {n} {ps : Events n} → Nested ps → v ps ≤ u ps
  nested-≤ [] = z≤n
  nested-≤ (none h) = nested-≤ h
  nested-≤ (only-A h) = m≤n⇒m≤1+n (nested-≤ h)
  nested-≤ (both h) = s≤s (nested-≤ h)

  -- suc u ∸ j = suc (u ∸ j) for j ≤ u.
  ∸-suc : ∀ u j → j ≤ u → suc u ∸ j ≡ suc (u ∸ j)
  ∸-suc u j j≤u = +-∸-assoc 1 j≤u

-- Contributions of the head index: in I, or in J.
in-I : ∀ {n} → Bool → Events n → ℕ → ℕ → ℕ
in-I A ps zero j = 0
in-I false ps (suc i) j = 0
in-I true ps (suc i) j = S ps i j

in-J : ∀ {n} → Bool → Events n → ℕ → ℕ → ℕ
in-J B ps i zero = 0
in-J false ps i (suc j) = 0
in-J true ps i (suc j) = S ps i j

recurrence : ∀ {n} A B (ps : Events n) i j → S ((A , B) ∷ ps) i j ≡ S ps i j + (in-I A ps i j + (in-J B ps i j + 0))
recurrence {n} A B ps i j = trans (count-cons 3 n (λ τ → T? (admissible ((A , B) ∷ ps) τ i j)))
  (cong₂ (λ x y → S ps i j + (x + (y + 0))) (first A i) (second B j))
  where
  first : ∀ A i → count (vectors 3 n) (λ τ → T? (admissible ((A , B) ∷ ps) (suc zero ∷ τ) i j)) ≡ in-I A ps i j
  first A zero = nothing n
  first false (suc i) = nothing n
  first true (suc i) = refl
  second : ∀ B j → count (vectors 3 n) (λ τ → T? (admissible ((A , B) ∷ ps) (suc (suc zero) ∷ τ) i j)) ≡ in-J B ps i j
  second B zero = nothing n
  second false (suc j) = nothing n
  second true (suc j) = refl

private
  ∸-pred : ∀ U j → suc j ≤ U → U ∸ j ≡ suc (U ∸ suc j)
  ∸-pred (suc U′) j (s≤s j≤U′) = ∸-suc U′ j j≤U′

in-J-false : ∀ {n} (ps : Events n) i j → in-J false ps i j ≡ 0
in-J-false ps i zero = refl
in-J-false ps i (suc j) = refl

-- #selections = C(v, j)·C(u − j, i).
selections : ∀ {n} {ps : Events n} → Nested ps → ∀ i j → S ps i j ≡ choose (v ps) j * choose (u ps ∸ j) i
selections [] zero zero = refl
selections [] zero (suc j) = refl
selections [] (suc i) zero = refl
selections [] (suc i) (suc j) = refl
selections {ps = _ ∷ ps} (none h) i j = trans (recurrence false false ps i j) (trans (cong (_+ (in-I false ps i j + (in-J false ps i j + 0))) (selections h i j)) (trans (cong (choose (v ps) j * choose (u ps ∸ j) i +_) (zeros i j)) (+-identityʳ _)))
  where
  zeros : ∀ i j → in-I false ps i j + (in-J false ps i j + 0) ≡ 0
  zeros zero zero = refl
  zeros zero (suc j) = refl
  zeros (suc i) zero = refl
  zeros (suc i) (suc j) = refl
selections {ps = _ ∷ ps} (only-A h) i j = trans (recurrence true false ps i j) (go i j)
  where
  V = v ps
  U = u ps
  go : ∀ i j → S ps i j + (in-I true ps i j + (in-J false ps i j + 0)) ≡ choose V j * choose (suc U ∸ j) i
  go zero zero = trans (+-identityʳ _) (selections h zero zero)
  go zero (suc j) = trans (+-identityʳ _) (selections h zero (suc j))
  go (suc i) j = trans (cong₂ (λ x y → x + (y + (in-J false ps (suc i) j + 0))) (selections h (suc i) j) (selections h i j))
    (trans (cong (λ z → choose V j * choose (U ∸ j) (suc i) + (choose V j * choose (U ∸ j) i + (z + 0))) (in-J-false ps (suc i) j)) (close (j ≤? U)))
    where
    close : Relation.Nullary.Dec (j ≤ U) → choose V j * choose (U ∸ j) (suc i) + (choose V j * choose (U ∸ j) i + (0 + 0)) ≡ choose V j * choose (suc U ∸ j) (suc i)
    close (yes j≤U) = trans (e (choose V j) (choose (U ∸ j) i) (choose (U ∸ j) (suc i))) (cong (λ t → choose V j * choose t (suc i)) (sym (∸-suc U j j≤U)))
      where e : ∀ c a b → c * b + (c * a + (0 + 0)) ≡ c * (a + b)
            e = solve-∀
    close (no j≰U) rewrite choose-above V j (Data.Nat.Properties.≤-<-trans (nested-≤ h) (≰⇒> j≰U)) = refl
selections {ps = _ ∷ ps} (both h) i j = trans (recurrence true true ps i j) (go i j)
  where
  V = v ps
  U = u ps
  c = choose
  go : ∀ i j → S ps i j + (in-I true ps i j + (in-J true ps i j + 0)) ≡ c (suc V) j * c (suc U ∸ j) i
  go zero zero = trans (+-identityʳ _) (selections h zero zero)
  go (suc i) zero = trans (cong₂ (λ x y → x + (y + 0)) (selections h (suc i) zero) (selections h i zero)) (e (c U i) (c U (suc i)))
    where e : ∀ a b → 1 * b + (1 * a + 0) ≡ 1 * (a + b)
          e = solve-∀
  go zero (suc j) = trans (cong₂ (λ x y → x + (0 + (y + 0))) (selections h zero (suc j)) (selections h zero j)) (e (c V j) (c V (suc j)))
    where e : ∀ a b → b * 1 + (0 + (a * 1 + 0)) ≡ (a + b) * 1
          e = solve-∀
  go (suc i) (suc j) = trans (cong₂ (λ x y → x + (y + (S ps (suc i) j + 0))) (selections h (suc i) (suc j)) (selections h i (suc j)))
    (trans (cong (λ z → c V (suc j) * c (U ∸ suc j) (suc i) + (c V (suc j) * c (U ∸ suc j) i + (z + 0))) (selections h (suc i) j)) (close (suc j ≤? U)))
    where
    close : Relation.Nullary.Dec (suc j ≤ U) →
      c V (suc j) * c (U ∸ suc j) (suc i) + (c V (suc j) * c (U ∸ suc j) i + (c V j * c (U ∸ j) (suc i) + 0)) ≡ (c V j + c V (suc j)) * c (U ∸ j) (suc i)
    close (yes sj≤U) rewrite ∸-pred U j sj≤U = e (c V j) (c V (suc j)) (c (U ∸ suc j) i) (c (U ∸ suc j) (suc i))
      where
      e : ∀ a b x y → b * y + (b * x + (a * (x + y) + 0)) ≡ (a + b) * (x + y)
      e = solve-∀
    close (no sj≰U) rewrite choose-above V (suc j) (Data.Nat.Properties.≤-<-trans (nested-≤ h) (≰⇒> sj≰U)) =
      e (c V j) (c (U ∸ j) (suc i))
      where e : ∀ a x → 0 * c (U ∸ suc j) (suc i) + (0 * c (U ∸ suc j) i + (a * x + 0)) ≡ (a + 0) * x
            e a x = trans (+-identityʳ (a * x)) (cong (_* x) (sym (+-identityʳ a)))
