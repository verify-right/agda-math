{-# OPTIONS --safe --without-K #-}
-- Mixed factorial moments of nested events.
--
-- For Boolean vectors a, b on J indices with bₖ ⇒ aₖ, put u = Σ a and
-- v = Σ b. The number of disjoint pairs (I, K) of index sets with
-- |I| = i, |K| = j, a true on I and b true on K is `mixed a b i j`
-- (recursion on the first index: it lies in neither set, in I, or in K),
-- and
--   mixed a b i j = C(v, j)·C(u − j, i)                       (`nested`):
-- choose the j indices of K among the v with b; they are among the u with
-- a, so I is chosen among the other u − j. No independence is used: the
-- identity holds outcome by outcome, so E[[G]·C(v, j)·C(u − j, i)] is the
-- sum over disjoint (I, K) of Pr[G ∧ ⋀_I A ∧ ⋀_K B]
-- (`Combinatorics.NestedMomentsExpectation`).
-- Source: HQC errors-and-erasures receiver cost moments (generating
--   function Πₖ(1 + (aₖ + bₖ)x + bₖx²) = (1 + x)^(u+v)); elementary.
module Combinatorics.NestedMoments where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (yes; no)
open import Probability.FixedWeight using (choose)
open import Probability.SliceMoments using (choose-above)
open import Probability.FactorialMoments NP.+-*-commutativeSemiring using (count)

-- f k when the flag is set and the index is k + 1; otherwise 0.
pick : Bool → (ℕ → ℕ) → ℕ → ℕ
pick _ f zero = 0
pick true f (suc k) = f k
pick false f (suc k) = 0

mixed : ∀ {J} → (Fin J → Bool) → (Fin J → Bool) → ℕ → ℕ → ℕ
mixed {zero} a b zero zero = 1
mixed {zero} a b _ _ = 0
mixed {suc J} a b i j = R i j + pick (a F.zero) (λ i′ → R i′ j) i + pick (b F.zero) (λ j′ → R i j′) j
  where R = mixed (λ k → a (F.suc k)) (λ k → b (F.suc k))

private
  pick-false : ∀ f k → pick false f k ≡ 0
  pick-false f zero = refl
  pick-false f (suc k) = refl

  vanish : ∀ v j m → v < j → choose v j * m ≡ 0
  vanish v j m v<j rewrite choose-above v j v<j = refl

  count-≤ : ∀ {J} (a b : Fin J → Bool) → (∀ k → b k ≡ true → a k ≡ true) → count b ≤ count a
  count-≤ {zero} a b _ = z≤n
  count-≤ {suc J} a b h with a F.zero in ea | b F.zero in eb
  ... | true | true = s≤s (count-≤ _ _ (λ k → h (F.suc k)))
  ... | true | false = NP.m≤n⇒m≤1+n (count-≤ _ _ (λ k → h (F.suc k)))
  ... | false | false = count-≤ _ _ (λ k → h (F.suc k))
  ... | false | true with () ← trans (sym (h F.zero eb)) ea

  -- (1 + m) − j = 1 + (m − j) for j ≤ m.
  shift : ∀ m j → j ≤ m → suc m ∸ j ≡ suc (m ∸ j)
  shift m j j≤m = NP.+-∸-assoc 1 j≤m

  arith₁ : ∀ c x y → c * x + c * y ≡ c * (y + x)
  arith₁ = solve-∀

  arith₂ : ∀ c d x y → c * x + c * y + d * (y + x) ≡ (d + c) * (y + x)
  arith₂ = solve-∀

nested : ∀ {J} (a b : Fin J → Bool) → (∀ k → b k ≡ true → a k ≡ true) →
  ∀ i j → mixed a b i j ≡ choose (count b) j * choose (count a ∸ j) i
nested {zero} a b h zero zero = refl
nested {zero} a b h zero (suc j) = refl
nested {zero} a b h (suc i) zero = refl
nested {zero} a b h (suc i) (suc j) = refl
nested {suc J} a b h i j with a F.zero in ea | b F.zero in eb
... | false | true with () ← trans (sym (h F.zero eb)) ea
... | false | false = trans (cong₂ (λ x y → R i j + x + y) (pick-false _ i) (pick-false _ j))
    (trans (NP.+-identityʳ _) (trans (NP.+-identityʳ _) (nested a′ b′ h′ i j)))
  where
  a′ = λ k → a (F.suc k)
  b′ = λ k → b (F.suc k)
  h′ = λ k → h (F.suc k)
  R = mixed a′ b′
... | true | false = trans (cong (λ y → R i j + pick true (λ i′ → R i′ j) i + y) (pick-false _ j)) (trans (NP.+-identityʳ _) (case i))
  where
  a′ = λ k → a (F.suc k)
  b′ = λ k → b (F.suc k)
  h′ = λ k → h (F.suc k)
  R = mixed a′ b′
  u = count a′
  v = count b′
  case : ∀ i → R i j + pick true (λ i′ → R i′ j) i ≡ choose v j * choose (suc u ∸ j) i
  case zero = trans (NP.+-identityʳ _) (nested a′ b′ h′ zero j)
  case (suc i′) with j NP.≤? u
  ... | yes j≤u = trans (cong₂ _+_ (nested a′ b′ h′ (suc i′) j) (nested a′ b′ h′ i′ j))
      (trans (arith₁ (choose v j) _ _) (cong (λ t → choose v j * choose t (suc i′)) (sym (shift u j j≤u))))
  ... | no j>u = trans (cong₂ _+_ (nested a′ b′ h′ (suc i′) j) (nested a′ b′ h′ i′ j))
      (trans (cong₂ _+_ (vanish v j _ v<j) (vanish v j _ v<j)) (sym (vanish v j _ v<j)))
    where v<j = NP.≤-<-trans (count-≤ a′ b′ h′) (NP.≰⇒> j>u)
... | true | true = case i j
  where
  a′ = λ k → a (F.suc k)
  b′ = λ k → b (F.suc k)
  h′ = λ k → h (F.suc k)
  R = mixed a′ b′
  u = count a′
  v = count b′
  IH = nested a′ b′ h′
  case : ∀ i j → R i j + pick true (λ i′ → R i′ j) i + pick true (λ j′ → R i j′) j ≡ choose (suc v) j * choose (suc u ∸ j) i
  case zero zero = cong (λ x → x + 0 + 0) (IH 0 0)
  case (suc i′) zero = trans (NP.+-identityʳ _) (trans (cong₂ _+_ (IH (suc i′) 0) (IH i′ 0))
    (solve′ (choose u (suc i′)) (choose u i′)))
    where solve′ : ∀ x y → (1 * x) + (1 * y) ≡ 1 * (y + x)
          solve′ = solve-∀
  case zero (suc j′) with suc j′ NP.≤? u
  ... | yes j≤u = trans (cong₂ (λ x y → x + 0 + y) (IH 0 (suc j′)) (IH 0 j′)) (solve′ (choose v (suc j′)) (choose v j′))
    where solve′ : ∀ c d → c * 1 + 0 + d * 1 ≡ (d + c) * 1
          solve′ = solve-∀
  ... | no j>u = trans (cong₂ (λ x y → x + 0 + y) (IH 0 (suc j′)) (IH 0 j′)) (solve′ (choose v (suc j′)) (choose v j′))
    where solve′ : ∀ c d → c * 1 + 0 + d * 1 ≡ (d + c) * 1
          solve′ = solve-∀
  case (suc i′) (suc j′) with suc j′ NP.≤? u
  ... | yes j≤u = begin
      R (suc i′) (suc j′) + R i′ (suc j′) + R (suc i′) j′
        ≡⟨ cong₂ _+_ (cong₂ _+_ (IH (suc i′) (suc j′)) (IH i′ (suc j′))) (IH (suc i′) j′) ⟩
      c * choose m (suc i′) + c * choose m i′ + d * choose (u ∸ j′) (suc i′)
        ≡⟨ cong (λ t → c * choose m (suc i′) + c * choose m i′ + d * choose t (suc i′)) (shift u (suc j′) j≤u) ⟩
      c * choose m (suc i′) + c * choose m i′ + d * (choose m i′ + choose m (suc i′))
        ≡⟨ arith₂ c d (choose m (suc i′)) (choose m i′) ⟩
      (d + c) * (choose m i′ + choose m (suc i′))
        ≡⟨ cong (λ t → (d + c) * choose t (suc i′)) (sym (shift u (suc j′) j≤u)) ⟩
      (d + c) * choose (u ∸ j′) (suc i′) ∎
    where
    open ≡-Reasoning
    c = choose v (suc j′)
    d = choose v j′
    m = u ∸ suc j′
  ... | no j>u = trans (cong₂ _+_ (cong₂ _+_ (trans (IH (suc i′) (suc j′)) (vanish v (suc j′) _ v<j)) (trans (IH i′ (suc j′)) (vanish v (suc j′) _ v<j))) (IH (suc i′) j′))
      (cong (_* choose (u ∸ j′) (suc i′)) (sym (trans (cong (choose v j′ +_) (choose-above v (suc j′) v<j)) (NP.+-identityʳ _))))
    where v<j = NP.≤-<-trans (count-≤ a′ b′ h′) (NP.≰⇒> j>u)
