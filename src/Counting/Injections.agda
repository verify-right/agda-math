{-# OPTIONS --safe --without-K #-}
-- Counting injections Fin k → Fin N (vectors with distinct entries).
--
--   #{w ∈ Fin Nᵏ : entries of w pairwise distinct} = N·(N−1)⋯(N−k+1)
--                                                         (`injections`).
-- Proof: a distinct vector x ∷ w is a distinct w (length k) and a head
-- x outside w. Swapping the sums, each distinct w has exactly N − k
-- admissible heads (`avoiding`), since a list of k distinct entries hits
-- exactly k points (`hits`).
-- Source: the falling factorial count of injective maps; it is the
-- complete-target case of TauCeti `UniformHypergraph.injHomCount_complete_right`
-- (Combinatorics/Hypergraph/HomDensity.lean), here for maps of sets.
module Counting.Injections where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; T)
open import Data.Bool.Properties using (T?)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (*-distribˡ-sum)
open import Counting.Finite

member : ∀ {N k} → Fin N → Vec (Fin N) k → Bool
member x [] = false
member x (y ∷ w) = does (x ≟ y) ∨ member x w

distinct : ∀ {N k} → Vec (Fin N) k → Bool
distinct [] = true
distinct (x ∷ w) = not (member x w) ∧ distinct w

-- N·(N−1)⋯(N−k+1).
falling : ℕ → ℕ → ℕ
falling N zero = 1
falling N (suc k) = (N ∸ k) * falling N k

private
  ext : ∀ {m} {f h : Fin m → ℕ} → (∀ i → f i ≡ h i) → sum f ≡ sum h
  ext {f = f} {h} e = sum-cong-≋ {x = f} {y = h} e

  ind-T : ∀ b → indicator (does (T? b)) ≡ indicator b
  ind-T true = refl
  ind-T false = refl

  ind-∧ : ∀ a b → indicator (a ∧ b) ≡ indicator b * indicator a
  ind-∧ true b = sym (NP.*-identityʳ _)
  ind-∧ false b = sym (NP.*-zeroʳ (indicator b))

  ind-not : ∀ b → indicator (not b) + indicator b ≡ 1
  ind-not true = refl
  ind-not false = refl

  -- Σ_x [x = y] = 1.
  single : ∀ {N} (y : Fin N) → sum (λ x → indicator (does (x ≟ y))) ≡ 1
  single {suc N} zero = cong suc (trans (ext {N} {h = λ _ → 0} (λ _ → refl)) (zeros N))
    where
    zeros : ∀ m → sum {m} (λ _ → 0) ≡ 0
    zeros zero = refl
    zeros (suc m) = zeros m
  single {suc N} (suc y) = single y

  outside : ∀ {N k} {x y : Fin N} (w : Vec (Fin N) k) → x ≡ y → member y w ≡ false → member x w ≡ false
  outside w refl e = e

-- A distinct list of length k contains exactly k points.
hits : ∀ {N k} (w : Vec (Fin N) k) → distinct w ≡ true → sum (λ x → indicator (member x w)) ≡ k
hits {N} [] _ = zeros′ {N}
  where
  zeros′ : ∀ {N} → sum {N} (λ _ → 0) ≡ 0
  zeros′ {zero} = refl
  zeros′ {suc N} = zeros′ {N}
hits {N} (y ∷ w) d = trans (ext pointwise) (trans (∑-distrib-+ {N} _ _) (cong₂ _+_ (single y) (hits w (dw (member y w) (distinct w) d))))
  where
  dw : ∀ a b → not a ∧ b ≡ true → b ≡ true
  dw false true _ = refl
  dw true _ ()
  dw false false ()
  out : ∀ a b → not a ∧ b ≡ true → a ≡ false
  out false _ _ = refl
  out true _ ()
  pointwise : ∀ x → indicator (does (x ≟ y) ∨ member x w) ≡ indicator (does (x ≟ y)) + indicator (member x w)
  pointwise x with x ≟ y
  ... | yes e = cong (λ b → 1 + indicator b) (sym (outside w e (out (member y w) (distinct w) d)))
  ... | no _ = refl

-- A distinct list of length k leaves N − k points.
avoiding : ∀ {N k} (w : Vec (Fin N) k) → distinct w ≡ true → sum (λ x → indicator (not (member x w))) ≡ N ∸ k
avoiding {N} {k} w d = trans (sym (NP.m+n∸n≡m S k)) (cong (_∸ k) (trans (cong (S +_) (sym (hits w d)))
  (trans (sym (∑-distrib-+ {N} _ _)) (trans (ext (λ x → ind-not (member x w))) (ones N)))))
  where
  S = sum {N} (λ x → indicator (not (member x w)))
  ones : ∀ m → sum {m} (λ _ → 1) ≡ m
  ones zero = refl
  ones (suc m) = cong suc (ones m)


injections : ∀ N k → count (vectors N k) (λ w → T? (distinct w)) ≡ falling N k
injections N zero = refl
injections N (suc k) = begin
  count (vectors N (suc k)) (λ w → T? (distinct w))
    ≡⟨ count-cons N k (λ w → T? (distinct w)) ⟩
  sum {N} (λ x → sum {M} (λ i → indicator (does (T? (distinct (x ∷ W i))))))
    ≡⟨ ext (λ x → ext (λ i → trans (ind-T _) (ind-∧ (not (member x (W i))) (distinct (W i))))) ⟩
  sum {N} (λ x → sum {M} (λ i → D i * A x i))
    ≡⟨ ∑-comm {N} {M} (λ x i → D i * A x i) ⟩
  sum {M} (λ i → sum {N} (λ x → D i * A x i))
    ≡⟨ ext (λ i → sym (*-distribˡ-sum (D i) (λ x → A x i))) ⟩
  sum {M} (λ i → D i * sum {N} (λ x → A x i))
    ≡⟨ ext (λ i → per i (distinct (W i)) refl) ⟩
  sum {M} (λ i → (N ∸ k) * D i)
    ≡⟨ sym (*-distribˡ-sum (N ∸ k) D) ⟩
  (N ∸ k) * sum {M} D
    ≡⟨ cong ((N ∸ k) *_) (trans (ext (λ i → sym (ind-T (distinct (W i))))) (injections N k)) ⟩
  (N ∸ k) * falling N k ∎
  where
  open ≡-Reasoning
  M = size (vectors N k)
  W = to (vectors N k)
  D = λ i → indicator (distinct (W i))
  A = λ x i → indicator (not (member x (W i)))
  per : ∀ i b → distinct (W i) ≡ b → D i * sum {N} (λ x → A x i) ≡ (N ∸ k) * D i
  per i true e = trans (cong₂ _*_ (cong indicator e) (avoiding (W i) e)) (trans (NP.*-identityˡ _) (sym (trans (cong (λ b → (N ∸ k) * indicator b) e) (NP.*-identityʳ (N ∸ k)))))
  per i false e = trans (cong (λ b → indicator b * sum {N} (λ x → A x i)) e) (sym (trans (cong (λ b → (N ∸ k) * indicator b) e) (NP.*-zeroʳ (N ∸ k))))
