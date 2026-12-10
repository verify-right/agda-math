{-# OPTIONS --safe --without-K #-}
-- Least fixed points of monotone maps on finite powersets, by iteration.
--
-- For a monotone F on subsets of Fin n, the iterates ⊥ ⊆ F ⊥ ⊆ F² ⊥ ⊆ …
-- ascend (`ascending`) and lie below every pre-fixed point F Y ⊆ Y
-- (`below`). While the iterates change, their size grows strictly, and
-- sizes are at most n, so some iterate with index ≤ n is fixed
-- (`stabilize`; the search compares consecutive iterates, a constructive
-- stopping criterion). That iterate is the least fixed point (`lfp`,
-- `fixed`, `least`).
-- Reference: B. A. Davey, H. A. Priestley, Introduction to Lattices and
--   Order, 2nd ed., CUP, 2002, Theorem 8.15 (Kleene iteration; here with
--   the explicit bound n on the chain length).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Subset using (Subset; _⊆_)
module Order.LeastFixedPoint {n : ℕ} (F : Subset n → Subset n)
  (mono : ∀ {p q} → p ⊆ q → F p ⊆ F q) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_; _+_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (⊥; ∣_∣; _⊂_; _∈_; _∉_)
open import Data.Fin.Subset.Properties using (⊆-min; ⊆-trans; ⊆-antisym; ∣p∣≤n; p⊂q⇒∣p∣<∣q∣; _∈?_)
open import Data.Fin.Properties using (any?)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Vec.Properties using (≡-dec)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

iter : ℕ → Subset n
iter zero = ⊥
iter (suc k) = F (iter k)

ascending : ∀ k → iter k ⊆ iter (suc k)
ascending zero = ⊆-min _
ascending (suc k) = mono (ascending k)

below : ∀ {Y} → F Y ⊆ Y → ∀ k → iter k ⊆ Y
below pre zero = ⊆-min _
below pre (suc k) = ⊆-trans (mono (below pre k)) pre

private
  _≟ˢ_ : (p q : Subset n) → Dec (p ≡ q)
  _≟ˢ_ = ≡-dec _≟ᵇ_

  -- p ⊆ q and p ≠ q give an element of q outside p.
  strict : ∀ {p q : Subset n} → p ⊆ q → p ≢ q → p ⊂ q
  strict {p} {q} p⊆q p≢q with any? (λ x → (x ∈? q) ×? ¬? (x ∈? p))
  ... | yes (x , x∈q , x∉p) = p⊆q , x , x∈q , x∉p
  ... | no none = ⊥-elim (p≢q (⊆-antisym p⊆q q⊆p))
    where
    q⊆p : q ⊆ p
    q⊆p {x} x∈q with x ∈? p
    ... | yes x∈p = x∈p
    ... | no x∉p = ⊥-elim (none (x , x∈q , x∉p))

  grow : ∀ k → iter (suc k) ≢ iter k → ∣ iter k ∣ < ∣ iter (suc k) ∣
  grow k ne = p⊂q⇒∣p∣<∣q∣ (strict (ascending k) (λ e → ne (sym e)))

  -- Search with fuel n − k, keeping k ≤ ∣ iter k ∣.
  search : ∀ fuel k → fuel + k ≡ n → k ≤ ∣ iter k ∣ → ∃ λ m → m ≤ n × iter (suc m) ≡ iter m
  search fuel k eq k≤ with iter (suc k) ≟ˢ iter k
  ... | yes fix = k , subst (k ≤_) eq (ℕP.m≤n+m k fuel) , fix
  search zero k eq k≤ | no ne = ⊥-elim (ℕP.<-irrefl refl (ℕP.<-≤-trans (ℕP.≤-<-trans (subst (_≤ ∣ iter k ∣) eq k≤) (grow k ne)) (∣p∣≤n (iter (suc k)))))
  search (suc fuel) k eq k≤ | no ne = search fuel (suc k) (trans (ℕP.+-suc fuel k) eq) (ℕP.≤-<-trans k≤ (grow k ne))

stabilize : ∃ λ m → m ≤ n × iter (suc m) ≡ iter m
stabilize = search n 0 (ℕP.+-identityʳ n) z≤n

lfp : Subset n
lfp = iter (proj₁ stabilize)

fixed : F lfp ≡ lfp
fixed = proj₂ (proj₂ stabilize)

least : ∀ {Y} → F Y ⊆ Y → lfp ⊆ Y
least pre = below pre (proj₁ stabilize)
