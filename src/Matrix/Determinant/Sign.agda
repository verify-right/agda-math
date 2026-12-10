{-# OPTIONS --safe --without-K #-}
-- The sign of a word over Fin m and sorting alternating functions.
--
-- For a word σ = σ₁…σ_d over Fin m let
--   ε(σ) = ∏_{i<j} sgn(σⱼ − σᵢ)                       (`ε`),
-- computed as ε(a ∷ σ) = P(a, σ)·ε(σ) with P(a, σ) = ∏_{b∈σ} sgn(b − a).
-- So ε(σ) = 0 when σ repeats a letter, and otherwise ε(σ) = ±1 is the
-- sign of the permutation sorting σ; no permutation group is needed.
-- ε is alternating (`ε-alternating`). The main lemma:
--   for every alternating G,  G(τ) = ε(τ)·G(sort τ)     (`sort-alternating`),
-- with insertion sort; each insertion step moves a letter past smaller
-- ones, one sign change each, and equal letters give 0 on both sides.
-- For words of length n over Fin n, sort τ is either 0, 1, …, n − 1
-- (pigeonhole, `increasing-identity`) or has two equal adjacent letters,
-- in which case ε(τ) = 0; hence
--   G(τ) = ε(τ)·G(0, 1, …, n − 1)                       (`square-alternating`).
-- This is the uniqueness of alternating forms up to their value at the
-- identity, which gives det(AB) = det(A)·det(B) (`Matrix.Determinant`).
-- References: S. Lang, Algebra, Chapter XIII, §4; the vanishing of
--   ε on non-injective words follows Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean, `Matrix.det_mul`
--   (`det_mul_aux`: terms with non-injective index maps cancel).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.Sign {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; _≤_; _<_)
open import Data.Fin.Properties using (<-cmp; _≤?_; <-irrefl; <-asym; toℕ<n; toℕ-injective; ≤-trans)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; allFin)
open import Data.Vec.Properties using (tabulate∘lookup; tabulate-cong)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
import Relation.Nullary
import Data.Vec.Base
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Alternating R
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

private
  variable m : ℕ

------------------------------------------------------------------------
-- Signs

-- sgn a b = sign of b − a.
sgn : Fin m → Fin m → Carrier
sgn a b with <-cmp a b
... | tri< _ _ _ = 1#
... | tri≈ _ _ _ = 0#
... | tri> _ _ _ = - 1#

private
  -0≈0 : - 0# ≈ 0#
  -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)
  neg-neg-one : - (- 1#) ≈ 1#
  neg-neg-one = solve 0 (:- (:- con (+ 1)) := con (+ 1)) refl

sgn-anti : ∀ (a b : Fin m) → sgn b a ≈ - sgn a b
sgn-anti a b with <-cmp a b | <-cmp b a
... | tri< _ _ _ | tri> _ _ _ = refl
... | tri≈ _ _ _ | tri≈ _ _ _ = sym -0≈0
... | tri> _ _ _ | tri< _ _ _ = sym neg-neg-one
... | tri< a<b _ _ | tri< b<a _ _ = ⊥-elim (<-asym a<b b<a)
... | tri< a<b _ _ | tri≈ _ P.refl _ = ⊥-elim (<-irrefl P.refl a<b)
... | tri≈ _ P.refl _ | tri< b<a _ _ = ⊥-elim (<-irrefl P.refl b<a)
... | tri≈ _ P.refl _ | tri> _ _ a<b = ⊥-elim (<-irrefl P.refl a<b)
... | tri> _ _ b<a | tri≈ _ P.refl _ = ⊥-elim (<-irrefl P.refl b<a)
... | tri> _ _ b<a | tri> _ _ a<b = ⊥-elim (<-asym a<b b<a)

sgn-self : ∀ (a : Fin m) → sgn a a ≈ 0#
sgn-self a with <-cmp a a
... | tri< a<a _ _ = ⊥-elim (<-irrefl P.refl a<a)
... | tri≈ _ _ _ = refl
... | tri> _ _ a<a = ⊥-elim (<-irrefl P.refl a<a)

sgn-< : ∀ {a b : Fin m} → a < b → sgn a b ≈ 1#
sgn-< {a = a} {b} a<b with <-cmp a b
... | tri< _ _ _ = refl
... | tri≈ _ P.refl _ = ⊥-elim (<-irrefl P.refl a<b)
... | tri> _ _ b<a = ⊥-elim (<-asym a<b b<a)

sgn-> : ∀ {a b : Fin m} → b < a → sgn a b ≈ - 1#
sgn-> {a = a} {b} b<a with <-cmp a b
... | tri< a<b _ _ = ⊥-elim (<-asym a<b b<a)
... | tri≈ _ P.refl _ = ⊥-elim (<-irrefl P.refl b<a)
... | tri> _ _ _ = refl

-- P(a, σ) = ∏_{b∈σ} sgn(b − a).
Pr : ∀ {d} → Fin m → Vec (Fin m) d → Carrier
Pr a [] = 1#
Pr a (b ∷ v) = sgn a b * Pr a v

ε : ∀ {d} → Vec (Fin m) d → Carrier
ε [] = 1#
ε (a ∷ v) = Pr a v * ε v

Pr-symmetric : ∀ d (a : Fin m) → Symmetric {d = d} (Pr a)
Pr-symmetric zero a = tt
Pr-symmetric (suc zero) a = tt , λ _ → tt
Pr-symmetric (suc (suc d)) a =
  (λ x y v → solve 3 (λ p q r → p :* (q :* r) := q :* (p :* r)) refl (sgn a x) (sgn a y) (Pr a v))
  , λ x → sym-scale (sgn a x) (Pr-symmetric (suc d) a)

ε-alternating : ∀ d → Alternating {X = Fin m} {d = d} ε
ε-alternating zero = tt
ε-alternating (suc zero) = tt , λ _ → tt
ε-alternating (suc (suc d)) = ((λ x y v → swap x y v) , (λ x v → trans (*-congʳ (trans (*-congʳ (sgn-self x)) (zeroˡ _))) (zeroˡ _)))
  , λ x → sym-alt (Pr-symmetric (suc d) x) (ε-alternating (suc d))
  where
  swap : ∀ x y v → (sgn x y * Pr x v) * (Pr y v * ε v) ≈ - ((sgn y x * Pr y v) * (Pr x v * ε v))
  swap x y v = trans (solve 4 (λ s p q e → (s :* p) :* (q :* e) := :- (((:- s) :* q) :* (p :* e))) refl (sgn x y) (Pr x v) (Pr y v) (ε v))
    (-‿cong (*-congʳ (*-congʳ (sym (sgn-anti x y)))))

------------------------------------------------------------------------
-- Insertion sort

insert : ∀ {d} → Fin m → Vec (Fin m) d → Vec (Fin m) (suc d)
insert a [] = a ∷ []
insert a (b ∷ v) with a ≤? b
... | yes _ = a ∷ b ∷ v
... | no _ = b ∷ insert a v

sort : ∀ {d} → Vec (Fin m) d → Vec (Fin m) d
sort [] = []
sort (a ∷ v) = insert a (sort v)

Sorted : ∀ {d} → Vec (Fin m) d → Set
Sorted [] = ⊤
Sorted (a ∷ []) = ⊤
Sorted (a ∷ b ∷ v) = a ≤ b × Sorted (b ∷ v)

private
  ≰⇒≥ : ∀ {a b : Fin m} → ¬ a ≤ b → b ≤ a
  ≰⇒≥ {a = a} {b} h = NP.<⇒≤ (NP.≰⇒> h)

  sorted-tail : ∀ {d} {a : Fin m} {v : Vec (Fin m) d} → Sorted (a ∷ v) → Sorted v
  sorted-tail {v = []} _ = tt
  sorted-tail {v = b ∷ v} (_ , s) = s

  insert-sorted′ : ∀ {d} {a b : Fin m} {v : Vec (Fin m) d} → b ≤ a → Sorted (b ∷ v) → Sorted (b ∷ insert a v)
  insert-sorted′ {v = []} b≤a _ = b≤a , tt
  insert-sorted′ {a = a} {v = c ∷ v} b≤a (b≤c , s) with a ≤? c
  ... | yes a≤c = b≤a , (a≤c , s)
  ... | no a≰c = b≤c , insert-sorted′ (≰⇒≥ a≰c) s

insert-sorted : ∀ {d} (a : Fin m) {v : Vec (Fin m) d} → Sorted v → Sorted (insert a v)
insert-sorted a {[]} _ = tt
insert-sorted a {b ∷ v} s with a ≤? b
... | yes a≤b = a≤b , s
... | no a≰b = insert-sorted′ (≰⇒≥ a≰b) s

sort-sorted : ∀ {d} (v : Vec (Fin m) d) → Sorted (sort v)
sort-sorted [] = tt
sort-sorted (a ∷ v) = insert-sorted a (sort-sorted v)

Pr-insert : ∀ {d} (a b : Fin m) (v : Vec (Fin m) d) → Pr a (insert b v) ≈ sgn a b * Pr a v
Pr-insert a b [] = refl
Pr-insert a b (c ∷ v) with b ≤? c
... | yes _ = refl
... | no _ = trans (*-congˡ (Pr-insert a b v))
  (solve 3 (λ p q r → p :* (q :* r) := q :* (p :* r)) refl (sgn a c) (sgn a b) (Pr a v))

Pr-sort : ∀ {d} (a : Fin m) (v : Vec (Fin m) d) → Pr a (sort v) ≈ Pr a v
Pr-sort a [] = refl
Pr-sort a (b ∷ v) = trans (Pr-insert a b (sort v)) (*-congˡ (Pr-sort a v))

private
  ≤-split : ∀ {a b : Fin m} → a ≤ b → a < b ⊎ a P.≡ b
  ≤-split {a = a} {b} a≤b with NP.m≤n⇒m<n∨m≡n a≤b
  ... | inj₁ a<b = inj₁ a<b
  ... | inj₂ eq = inj₂ (toℕ-injective eq)

  -- If a < b and b ∷ v is sorted, every letter of b ∷ v exceeds a.
  above-one : ∀ {d} {a b : Fin m} {v : Vec (Fin m) d} → a < b → Sorted (b ∷ v) → Pr a (b ∷ v) ≈ 1#
  above-one {v = []} a<b _ = trans (*-identityʳ _) (sgn-< a<b)
  above-one {v = c ∷ v} a<b (b≤c , s) = trans (*-cong (sgn-< a<b) (above-one (NP.<-≤-trans a<b b≤c) s)) (*-identityˡ 1#)

insert-alternating : ∀ {d} {G : Vec (Fin m) (suc d) → Carrier} → Alternating G →
  ∀ a (ρ : Vec (Fin m) d) → Sorted ρ → G (a ∷ ρ) ≈ Pr a ρ * G (insert a ρ)
insert-alternating alt a [] _ = sym (*-identityˡ _)
insert-alternating {G = G} ((swap , same) , rest) a (b ∷ ρ) s with a ≤? b
... | yes a≤b with ≤-split a≤b
...   | inj₁ a<b = sym (trans (*-congʳ (above-one a<b s)) (*-identityˡ _))
...   | inj₂ P.refl = trans (same a ρ) (sym (trans (*-congʳ (trans (*-congʳ (sgn-self a)) (zeroˡ _))) (zeroˡ _)))
insert-alternating {G = G} ((swap , same) , rest) a (b ∷ ρ) s | no a≰b = begin
  G (a ∷ b ∷ ρ)                                  ≈⟨ swap a b ρ ⟩
  - G (b ∷ a ∷ ρ)                                ≈⟨ -‿cong (insert-alternating (rest b) a ρ (sorted-tail s)) ⟩
  - (Pr a ρ * G (b ∷ insert a ρ))                 ≈⟨ solve 2 (λ p g → :- (p :* g) := ((:- con (+ 1)) :* p) :* g) refl _ _ ⟩
  (- 1# * Pr a ρ) * G (b ∷ insert a ρ)             ≈⟨ *-congʳ (*-congʳ (sym (sgn-> (NP.≰⇒> a≰b)))) ⟩
  (sgn a b * Pr a ρ) * G (b ∷ insert a ρ)          ∎

sort-alternating : ∀ {d} {G : Vec (Fin m) d → Carrier} → Alternating G → ∀ τ → G τ ≈ ε τ * G (sort τ)
sort-alternating alt [] = sym (*-identityˡ _)
sort-alternating {G = G} (head , rest) (a ∷ τ) = begin
  G (a ∷ τ)                                       ≈⟨ sort-alternating (rest a) τ ⟩
  ε τ * G (a ∷ sort τ)                             ≈⟨ *-congˡ (insert-alternating (head , rest) a (sort τ) (sort-sorted τ)) ⟩
  ε τ * (Pr a (sort τ) * G (insert a (sort τ)))    ≈⟨ *-congˡ (*-congʳ (Pr-sort a τ)) ⟩
  ε τ * (Pr a τ * G (sort (a ∷ τ)))                ≈⟨ solve 3 (λ e p g → e :* (p :* g) := (p :* e) :* g) refl _ _ _ ⟩
  (Pr a τ * ε τ) * G (sort (a ∷ τ))                ∎

------------------------------------------------------------------------
-- Words of length n over Fin n

-- Strictly increasing with every letter ≥ ℓ.
Increasing : ∀ {d} → ℕ → Vec (Fin m) d → Set
Increasing ℓ [] = ⊤
Increasing ℓ (a ∷ v) = ℓ ℕ.≤ toℕ a × Increasing (suc (toℕ a)) v

private
  bound : ∀ {d} ℓ (v : Vec (Fin m) d) → Increasing ℓ v → ℓ ℕ.≤ m → ℓ ℕ.+ d ℕ.≤ m
  bound {m = m} ℓ [] _ ℓ≤m = P.subst (ℕ._≤ m) (P.sym (NP.+-identityʳ ℓ)) ℓ≤m
  bound {m = m} {d = suc d} ℓ (a ∷ v) (ℓ≤a , inc) _ = P.subst (ℕ._≤ m) (P.sym (NP.+-suc ℓ d))
    (NP.≤-trans (s≤s (NP.+-monoˡ-≤ d ℓ≤a)) (bound (suc (toℕ a)) v inc (toℕ<n a)))

-- An increasing word with ℓ + d = m letters ≥ ℓ is ℓ, ℓ + 1, …, m − 1.
increasing-tight : ∀ {d} ℓ (v : Vec (Fin m) d) → Increasing ℓ v → ℓ ℕ.+ d P.≡ m → ∀ i → toℕ (lookup v i) P.≡ ℓ ℕ.+ toℕ i
increasing-tight {d = suc d} ℓ (a ∷ v) (ℓ≤a , inc) eq i = go i
  where
  a≡ℓ : toℕ a P.≡ ℓ
  a≡ℓ = NP.≤-antisym (NP.+-cancelʳ-≤ d (toℕ a) ℓ (NP.≤-pred (P.subst (suc (toℕ a) ℕ.+ d ℕ.≤_) (P.trans (P.sym eq) (NP.+-suc ℓ d))
          (bound (suc (toℕ a)) v inc (toℕ<n a))))) ℓ≤a
  go : ∀ i → toℕ (lookup (a ∷ v) i) P.≡ ℓ ℕ.+ toℕ i
  go Fin.zero = P.trans a≡ℓ (P.sym (NP.+-identityʳ ℓ))
  go (Fin.suc j) = P.trans (increasing-tight (suc (toℕ a)) v inc (P.trans (P.cong (λ t → suc t ℕ.+ d) a≡ℓ) (P.trans (P.sym (NP.+-suc ℓ d)) eq)) j)
    (P.trans (P.cong (λ t → suc t ℕ.+ toℕ j) a≡ℓ) (P.sym (NP.+-suc ℓ (toℕ j))))

increasing-identity : ∀ {n} (v : Vec (Fin n) n) → Increasing 0 v → v P.≡ allFin n
increasing-identity {n} v inc = P.trans (P.sym (tabulate∘lookup v))
  (tabulate-cong (λ i → toℕ-injective (increasing-tight 0 v inc P.refl i)))

private
  -- A sorted word with first letter ≥ ℓ is increasing or repeats a letter.
  Above : ∀ {d} → ℕ → Vec (Fin m) d → Set
  Above ℓ [] = ⊤
  Above ℓ (a ∷ _) = ℓ ℕ.≤ toℕ a

  classify : ∀ {d} ℓ (v : Vec (Fin m) d) → Sorted v → Above ℓ v → Increasing ℓ v ⊎ Adjacent v
  classify ℓ [] _ _ = inj₁ tt
  classify ℓ (a ∷ []) _ h = inj₁ (h , tt)
  classify ℓ (a ∷ b ∷ v) (a≤b , s) h with ≤-split a≤b
  ... | inj₂ P.refl = inj₂ (here a v)
  ... | inj₁ a<b with classify (suc (toℕ a)) (b ∷ v) s a<b
  ...   | inj₁ inc = inj₁ (h , inc)
  ...   | inj₂ adj = inj₂ (there a adj)

  above-zero : ∀ {d} (v : Vec (Fin m) d) → Above 0 v
  above-zero [] = tt
  above-zero (a ∷ v) = z≤n

-- For words of length n over Fin n: G(τ) = ε(τ)·G(0, 1, …, n − 1).
square-alternating : ∀ {n} {G : Vec (Fin n) n → Carrier} → Alternating G → ∀ τ → G τ ≈ ε τ * G (allFin n)
square-alternating {n} {G} alt τ with classify 0 (sort τ) (sort-sorted τ) (above-zero (sort τ))
... | inj₁ inc = trans (sort-alternating alt τ) (*-congˡ (reflexive (P.cong G (increasing-identity (sort τ) inc))))
... | inj₂ adj = begin
  G τ                         ≈⟨ sort-alternating alt τ ⟩
  ε τ * G (sort τ)            ≈⟨ *-congˡ (adjacent-zero alt adj) ⟩
  ε τ * 0#                    ≈⟨ zeroʳ _ ⟩
  0#                          ≈⟨ zeroˡ _ ⟨
  0# * G (allFin n)           ≈⟨ *-congʳ ε≈0 ⟨
  ε τ * G (allFin n)          ∎
  where
  ε≈0 : ε τ ≈ 0#
  ε≈0 = trans (sort-alternating (ε-alternating n) τ) (trans (*-congˡ (adjacent-zero (ε-alternating n) adj)) (zeroʳ _))

------------------------------------------------------------------------
-- ε of the identity word

private
  increasing-weaken : ∀ {d} {ℓ ℓ′} (v : Vec (Fin m) d) → ℓ′ ℕ.≤ ℓ → Increasing ℓ v → Increasing ℓ′ v
  increasing-weaken [] _ _ = tt
  increasing-weaken (a ∷ v) ℓ′≤ℓ (ℓ≤a , inc) = NP.≤-trans ℓ′≤ℓ ℓ≤a , inc

  -- Every letter of v exceeds a.
  Pr-above : ∀ {d} (a : Fin m) (v : Vec (Fin m) d) → Increasing (suc (toℕ a)) v → Pr a v ≈ 1#
  Pr-above a [] _ = refl
  Pr-above a (b ∷ v) (a<b , inc) = trans (*-cong (sgn-< a<b) (Pr-above a v (increasing-weaken v (NP.m≤n⇒m≤1+n a<b) inc))) (*-identityˡ 1#)

ε-increasing : ∀ {d} ℓ (v : Vec (Fin m) d) → Increasing ℓ v → ε v ≈ 1#
ε-increasing ℓ [] _ = refl
ε-increasing ℓ (a ∷ v) (_ , inc) = trans (*-cong (Pr-above a v inc) (ε-increasing (suc (toℕ a)) v inc)) (*-identityˡ 1#)

private
  tabulate-increasing : ∀ {d} ℓ (f : Fin d → Fin m) → (∀ i → toℕ (f i) P.≡ ℓ ℕ.+ toℕ i) → Increasing ℓ (tabulate f)
  tabulate-increasing {d = zero} ℓ f h = tt
  tabulate-increasing {d = suc d} ℓ f h =
    P.subst (ℓ ℕ.≤_) (P.sym (P.trans (h Fin.zero) (NP.+-identityʳ ℓ))) NP.≤-refl
    , tabulate-increasing (suc (toℕ (f Fin.zero))) (λ i → f (Fin.suc i))
        (λ i → P.trans (h (Fin.suc i)) (P.trans (NP.+-suc ℓ (toℕ i)) (P.cong (λ t → suc t ℕ.+ toℕ i) (P.sym (P.trans (h Fin.zero) (NP.+-identityʳ ℓ))))))

ε-identity : ∀ n → ε (allFin n) ≈ 1#
ε-identity n = ε-increasing 0 (allFin n) (tabulate-increasing 0 (λ i → i) (λ i → P.refl))

------------------------------------------------------------------------
-- Increasing words as order embeddings

private
  increasing-lower : ∀ {d} {ℓ} (v : Vec (Fin m) d) → Increasing ℓ v → ∀ i → ℓ ℕ.≤ toℕ (lookup v i)
  increasing-lower (a ∷ v) (ℓ≤a , _) Fin.zero = ℓ≤a
  increasing-lower (a ∷ v) (ℓ≤a , inc) (Fin.suc i) = NP.≤-trans ℓ≤a (NP.<⇒≤ (increasing-lower v inc i))

-- An increasing word is strictly monotone as a map Fin d → Fin m.
increasing-strict : ∀ {d} {ℓ} (S : Vec (Fin m) d) → Increasing ℓ S → ∀ {i j} → i < j → lookup S i < lookup S j
increasing-strict (a ∷ S) (_ , inc) {Fin.zero} {Fin.suc j} _ = increasing-lower S inc j
increasing-strict (a ∷ S) (_ , inc) {Fin.suc i} {Fin.suc j} (s≤s i<j) = increasing-strict S inc i<j

increasing-reflect : ∀ {d} {ℓ} (S : Vec (Fin m) d) → Increasing ℓ S → ∀ {i j} → lookup S i < lookup S j → i < j
increasing-reflect S inc {i} {j} lt with <-cmp i j
... | tri< i<j _ _ = i<j
... | tri≈ _ P.refl _ = ⊥-elim (<-irrefl P.refl lt)
... | tri> _ _ j<i = ⊥-elim (<-asym lt (increasing-strict S inc j<i))

-- If S is increasing and S ∘ σ is increasing, then σ is increasing.
pullback-increasing : ∀ {d e} {ℓ} (S : Vec (Fin m) d) → Increasing ℓ S → ∀ {ℓ′} (σ : Vec (Fin d) e) →
  Increasing ℓ′ (Data.Vec.Base.map (lookup S) σ) → Increasing 0 σ
pullback-increasing S inc [] _ = tt
pullback-increasing S inc (a ∷ σ) (_ , rest) = z≤n , go a σ rest
  where
  go : ∀ {e} a (σ : Vec _ e) → Increasing (suc (toℕ (lookup S a))) (Data.Vec.Base.map (lookup S) σ) → Increasing (suc (toℕ a)) σ
  go a [] _ = tt
  go a (c ∷ σ) (lt , rest) = increasing-reflect S inc lt , go c σ rest

-- Increasing is decidable.
increasing? : ∀ {d} ℓ (v : Vec (Fin m) d) → Relation.Nullary.Dec (Increasing ℓ v)
increasing? ℓ [] = yes tt
increasing? ℓ (a ∷ v) with ℓ NP.≤? toℕ a | increasing? (suc (toℕ a)) v
... | yes p | yes q = yes (p , q)
... | no ¬p | _ = no (λ h → ¬p (proj₁ h))
... | yes _ | no ¬q = no (λ h → ¬q (proj₂ h))

-- A sorted word is increasing or repeats a letter.
sort-classify : ∀ {d} (v : Vec (Fin m) d) → Increasing 0 (sort v) ⊎ Adjacent (sort v)
sort-classify v = classify 0 (sort v) (sort-sorted v) (above-zero (sort v))

-- ε vanishes when the sorted word repeats a letter.
ε-repeated : ∀ {d} (v : Vec (Fin m) d) → Adjacent (sort v) → ε v ≈ 0#
ε-repeated {d = d} v adj = trans (sort-alternating (ε-alternating d) v) (trans (*-congˡ (adjacent-zero (ε-alternating d) adj)) (zeroʳ _))
