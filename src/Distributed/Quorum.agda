------------------------------------------------------------------------
-- Quorum intersection
--
-- For subsets p, q of n nodes, |p| + |q| ≤ n + |p ∩ q| (`inclusion-exclusion`).
-- Hence two quorums with |p| + |q| > n share a node (`intersect`); in
-- particular any two majorities (2|p| > n) intersect, and with n = 3f + 1
-- nodes any two sets of 2f + 1 nodes share at least f + 1 nodes, so they
-- share an honest node when at most f nodes are faulty (`byzantine`).
-- The common node is computed.
--
-- References: D. K. Gifford, "Weighted voting for replicated data",
-- SOSP 1979, doi:10.1145/800215.806583 (read/write quorums with
-- r + w > n); M. Castro and B. Liskov, "Practical Byzantine fault
-- tolerance", OSDI 1999, §4 (quorums of 2f + 1 among 3f + 1 replicas).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Distributed.Quorum where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; inside; outside; ∣_∣; _∩_; _∈_; Nonempty)

open import Data.Nat.Base as ℕ using (ℕ; _+_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using ()
open import Data.Vec.Base using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst; subst₂)

private
  both : ∀ a b n c → a + b ≤ n + c → ℕ.suc a + ℕ.suc b ≤ ℕ.suc n + ℕ.suc c
  both a b n c h = subst₂ _≤_ (sym (cong ℕ.suc (ℕP.+-suc a b)))
                              (sym (cong ℕ.suc (ℕP.+-suc n c))) (s≤s (s≤s h))

  right : ∀ a b n c → a + b ≤ n + c → a + ℕ.suc b ≤ ℕ.suc n + c
  right a b n c h = subst (_≤ ℕ.suc n + c) (sym (ℕP.+-suc a b)) (s≤s h)

inclusion-exclusion : ∀ {n} (p q : Subset n) → ∣ p ∣ + ∣ q ∣ ≤ n + ∣ p ∩ q ∣
inclusion-exclusion [] [] = z≤n
inclusion-exclusion {ℕ.suc n} (inside ∷ p) (inside ∷ q) =
  both (∣ p ∣) (∣ q ∣) n (∣ p ∩ q ∣) (inclusion-exclusion p q)
inclusion-exclusion (inside ∷ p) (outside ∷ q) = s≤s (inclusion-exclusion p q)
inclusion-exclusion {ℕ.suc n} (outside ∷ p) (inside ∷ q) =
  right (∣ p ∣) (∣ q ∣) n (∣ p ∩ q ∣) (inclusion-exclusion p q)
inclusion-exclusion (outside ∷ p) (outside ∷ q) = ℕP.m≤n⇒m≤1+n (inclusion-exclusion p q)

-- A subset with a positive count has a member.
member : ∀ {n} (r : Subset n) → 0 < ∣ r ∣ → Nonempty r
member (inside ∷ r) _ = zero , here
member (outside ∷ r) pos = let (i , i∈) = member r pos in suc i , there i∈

intersect : ∀ {n} (p q : Subset n) → n < ∣ p ∣ + ∣ q ∣ → Nonempty (p ∩ q)
intersect {n} p q big = member (p ∩ q)
  (ℕP.+-cancelˡ-< n 0 ∣ p ∩ q ∣
    (subst (_< n + ∣ p ∩ q ∣) (sym (ℕP.+-identityʳ n))
      (ℕP.<-≤-trans big (inclusion-exclusion p q))))

-- Two majorities intersect.
majorities : ∀ {n} (p q : Subset n) → n < 2 ℕ.* ∣ p ∣ → n < 2 ℕ.* ∣ q ∣ →
             Nonempty (p ∩ q)
majorities {n} p q mp mq = intersect p q (ℕP.*-cancelˡ-< 2 n (∣ p ∣ + ∣ q ∣)
  (subst (2 ℕ.* n <_) (sym (double (∣ p ∣) (∣ q ∣)))
    (subst (_< 2 ℕ.* ∣ p ∣ + 2 ℕ.* ∣ q ∣) (sym (twice n))
       (ℕP.+-mono-< mp mq))))
  where
  double : ∀ a b → 2 ℕ.* (a + b) ≡ 2 ℕ.* a + 2 ℕ.* b
  double = solve-∀
  twice : ∀ n → 2 ℕ.* n ≡ n + n
  twice = solve-∀

-- Byzantine quorums: with n = 3f + 1 and |p|, |q| ≥ 2f + 1 the inclusion-exclusion
-- has at least f + 1 nodes.
byzantine : ∀ f (p q : Subset (3 ℕ.* f ℕ.+ 1)) →
            2 ℕ.* f ℕ.+ 1 ≤ ∣ p ∣ → 2 ℕ.* f ℕ.+ 1 ≤ ∣ q ∣ →
            f ℕ.+ 1 ≤ ∣ p ∩ q ∣
byzantine f p q bp bq = ℕP.+-cancelˡ-≤ (3 ℕ.* f ℕ.+ 1) (f ℕ.+ 1) ∣ p ∩ q ∣
  (ℕP.≤-trans (subst (_≤ (2 ℕ.* f ℕ.+ 1) + (2 ℕ.* f ℕ.+ 1)) (law f) ℕP.≤-refl)
    (ℕP.≤-trans (ℕP.+-mono-≤ bp bq) (inclusion-exclusion p q)))
  where
  law : ∀ f → (2 ℕ.* f ℕ.+ 1) + (2 ℕ.* f ℕ.+ 1) ≡ (3 ℕ.* f ℕ.+ 1) + (f ℕ.+ 1)
  law = solve-∀
