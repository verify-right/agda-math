{-# OPTIONS --safe --without-K #-}
-- The binary trees with s nodes are in bijection with Fin (C s), where C s is the Catalan number.
--
-- `Combinatorics.PlaneForests` proves that `trees s` has length C s and lists exactly the trees with s nodes.
-- Here: no tree is listed twice (`trees-unique`). So the list numbers the trees (`trees↔`): every tree has
-- a rank below C s, and every rank gives back its tree.
-- Why no tree occurs twice: the list for s + 1 joins blocks, one for each size i of the left subtree. Trees in
-- different blocks have left subtrees of different size. Inside a block, `node` is injective.
-- Source: R. P. Stanley, Enumerative Combinatorics Vol. 2, §6.2 (binary trees and Catalan numbers).
module Combinatorics.PlaneTreeRank where

open import Combinatorics.PlaneForests
open import Counting.Enumeration using (enumerated)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map; _++_; length; cartesianProductWith)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-cartesianProductWith⁻)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as Uniqueₚ
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
open import Data.Product.Base using (Σ; ∃; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_↔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

private
  ∈-cat≤⁻ : ∀ {A : Set} k (f : ℕ → List A) {x} → x ∈ cat≤ k f → ∃ λ i → i ≤ k × x ∈ f i
  ∈-cat≤⁻ zero f m = 0 , z≤n , m
  ∈-cat≤⁻ (suc k) f m with ∈-++⁻ (f 0) m
  ... | inj₁ m₀ = 0 , z≤n , m₀
  ... | inj₂ m₁ = let i , i≤k , mᵢ = ∈-cat≤⁻ k (λ j → f (suc j)) m₁ in suc i , s≤s i≤k , mᵢ

  -- Lists without duplicates can be joined if a function `tag` tells from which list an element comes.
  cat≤-unique : ∀ {A : Set} (tag : A → ℕ) o k (f : ℕ → List A) →
                (∀ i → Unique (f i)) → (∀ i {x} → x ∈ f i → tag x ≡ o + i) → Unique (cat≤ k f)
  cat≤-unique tag o zero f u t = u 0
  cat≤-unique tag o (suc k) f u t = Uniqueₚ.++⁺ (u 0)
    (cat≤-unique tag (suc o) k (λ i → f (suc i)) (λ i → u (suc i)) (λ i m → trans (t (suc i) m) (ℕₚ.+-suc o i)))
    λ (m₀ , m₁) → let i , _ , mᵢ = ∈-cat≤⁻ k (λ j → f (suc j)) m₁ in
      ℕₚ.0≢1+n (ℕₚ.+-cancelˡ-≡ o 0 (suc i) (trans (sym (t 0 m₀)) (t (suc i) mᵢ)))

  pairs≡ : ∀ {A B D : Set} (g : A → B → D) xs ys → pairs g xs ys ≡ cartesianProductWith g xs ys
  pairs≡ g [] ys = refl
  pairs≡ g (x ∷ xs) ys = cong (map (g x) ys ++_) (pairs≡ g xs ys)

  node-injective : ∀ {l l′ r r′} → node l r ≡ node l′ r′ → l ≡ l′ × r ≡ r′
  node-injective refl = refl , refl

  leftSize : Bin → ℕ
  leftSize leaf = 0
  leftSize (node l _) = size l

  leftSize-pairs : ∀ f i ys {b} → b ∈ pairs node (tr f i) ys → leftSize b ≡ i
  leftSize-pairs f i ys m
    with l , _ , l∈ , _ , refl ← ∈-cartesianProductWith⁻ node (tr f i) ys (subst (_ ∈_) (pairs≡ node (tr f i) ys) m)
    = All.lookup (tr-sound f i) l∈

tr-unique : ∀ f s → Unique (tr f s)
tr-unique f zero = [] ∷ []
tr-unique zero (suc s) = []
tr-unique (suc f) (suc s) = cat≤-unique leftSize 0 s _
  (λ i → subst Unique (sym (pairs≡ node (tr f i) (tr f (s ∸ i))))
           (Uniqueₚ.cartesianProductWith⁺ node node-injective (tr-unique f i) (tr-unique f (s ∸ i))))
  (λ i → leftSize-pairs f i (tr f (s ∸ i)))

trees-unique : ∀ s → Unique (trees s)
trees-unique s = tr-unique s s

-- Binary trees with s nodes.
Trees : ℕ → Set
Trees s = Σ Bin (λ b → size b ≡ s)

trees↔ : ∀ s → Trees s ↔ Fin (C s)
trees↔ s = subst (λ n → Trees s ↔ Fin n) (trees-count s)
  (enumerated (trees s) ℕₚ.≡-irrelevant (trees-unique s) (trees-sound s) λ {b} e → subst (λ n → b ∈ trees n) e (trees-complete b))
