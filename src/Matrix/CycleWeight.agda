{-# OPTIONS --safe --without-K #-}
-- Weights of cyclic words and the trace of the transfer matrix.
--
-- A cyclic word z of length M over Fin q has weight
--   cycle-weight M z = ∏_{j<M} T(z_j, z_{j+1 mod M}).
-- Splitting off the closing edge, cycle-weight (k+1) (a ∷ w) is the open
-- path weight chain a w a of `Matrix.Transfer` (`cycle-chain`), so the
-- total cycle weight is the trace of the transfer matrix
--   Σ_z cycle-weight (k+1) z = Σ_a (T^(k+1))_aa              (`cycle-trace`),
-- via `Matrix.Transfer.cycles` with the alphabet Fin q.
-- Reference: R. P. Stanley, Enumerative Combinatorics I, 2nd ed., CUP,
--   2012, §4.7, Theorem 4.7.1.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Fin.Base using (Fin)
module Matrix.CycleWeight {c ℓ} (R : CommutativeSemiring c ℓ) (q : ℕ)
  (T : Fin q → Fin q → CommutativeSemiring.Carrier R) where

open CommutativeSemiring R renaming (_+_ to _⊕_)
open import Data.Nat.Base as ℕ using (zero; suc; _%_)
open import Data.Nat.DivMod using (m%n<n; m<n⇒m%n≡m; n%n≡0)
open import Data.Fin.Base as F using (toℕ; fromℕ<; fromℕ; inject₁)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ-injective; toℕ<n; toℕ-inject₁; toℕ-fromℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
import Data.List.Base as List
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
import Algebra.Properties.CommutativeMonoid.Sum *-commutativeMonoid as Prod
open Prod using () renaming (sum to ∏; sum-cong-≋ to ∏-cong)
open import Algebra.Properties.Monoid.Sum *-monoid using () renaming (sum-init-last to ∏-init-last)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Function.Bundles using (mk↔ₛ′)
open import Counting.Finite using (Finite; vectors)
open import Counting.WeightedFinite +-commutativeMonoid using (Σ[_]; Σ-cong; enumeration-independent; vectorsᴱ; cons-sum)
import Matrix.Transfer R (List.allFin q) as Tr

-- j + 1 on ℤ/M.
next : ∀ {M} .{{_ : NonZero M}} → Fin M → Fin M
next {M} j = fromℕ< (m%n<n (suc (toℕ j)) M)

cycle-weight : ∀ M .{{_ : NonZero M}} → Vec (Fin q) M → Carrier
cycle-weight M z = ∏ {M} (λ j → T (lookup z j) (lookup z (next j)))

------------------------------------------------------------------------
-- Cycles are closed paths.

-- Weight of the path z₀ → z₁ → … → z_k.
path : ∀ {k} → Vec (Fin q) (suc k) → Carrier
path {k} z = ∏ {k} (λ j → T (lookup z (inject₁ j)) (lookup z (F.suc j)))

chain-path : ∀ {k} a (w : Vec (Fin q) k) b → Tr.chain T a w b ≈ path (a ∷ w) * T (lookup (a ∷ w) (fromℕ k)) b
chain-path a [] b = sym (*-identityˡ (T a b))
chain-path a (c ∷ w) b = begin
  T a c * Tr.chain T c w b                                 ≈⟨ *-congˡ (chain-path c w b) ⟩
  T a c * (path (c ∷ w) * T (lookup (c ∷ w) (fromℕ _)) b)  ≈⟨ sym (*-assoc _ _ _) ⟩
  (T a c * path (c ∷ w)) * T (lookup (c ∷ w) (fromℕ _)) b  ∎

cycle-chain : ∀ {k} a (w : Vec (Fin q) k) → cycle-weight (suc k) (a ∷ w) ≈ Tr.chain T a w a
cycle-chain {k} a w = begin
  cycle-weight (suc k) z
    ≈⟨ ∏-init-last (λ j → T (lookup z j) (lookup z (next j))) ⟩
  ∏ {k} (λ j → T (lookup z (inject₁ j)) (lookup z (next (inject₁ j)))) * T (lookup z (fromℕ k)) (lookup z (next (fromℕ k)))
    ≈⟨ *-cong (∏-cong {k} (λ j → reflexive (P.cong (λ i → T (lookup z (inject₁ j)) (lookup z i)) (step j))))
              (reflexive (P.cong (λ i → T (lookup z (fromℕ k)) (lookup z i)) wrap)) ⟩
  path z * T (lookup z (fromℕ k)) a
    ≈⟨ sym (chain-path a w a) ⟩
  Tr.chain T a w a ∎
  where
  z = a ∷ w
  step : ∀ (j : Fin k) → next {suc k} (inject₁ j) ≡ F.suc j
  step j = toℕ-injective (P.trans (toℕ-fromℕ< _) (P.trans (P.cong (λ u → suc u % suc k) (toℕ-inject₁ j))
    (m<n⇒m%n≡m (ℕ.s≤s (toℕ<n j)))))
  wrap : next {suc k} (fromℕ k) ≡ F.zero
  wrap = toℕ-injective (P.trans (toℕ-fromℕ< _) (P.trans (P.cong (λ u → suc u % suc k) (toℕ-fromℕ k)) (n%n≡0 (suc k))))

------------------------------------------------------------------------
-- Sums over the alphabet and over words.

-- Fin q enumerated by itself.
letters : Finite (Fin q)
letters = record { size = q ; enumerate = mk↔ₛ′ (λ i → i) (λ i → i) (λ _ → P.refl) (λ _ → P.refl) }

private
  over-tabulate : ∀ {k} (g : Fin k → Fin q) (f : Fin q → Carrier) → Tr.over (List.tabulate g) f ≈ sum {k} (λ i → f (g i))
  over-tabulate {zero} g f = refl
  over-tabulate {suc k} g f = +-congˡ (over-tabulate (λ i → g (F.suc i)) f)

alphabet-sum : ∀ f → Tr.Σ f ≈ Σ[ letters ] f
alphabet-sum f = over-tabulate (λ i → i) f

word-sum : ∀ k F → Tr.Σʷ k F ≈ Σ[ vectorsᴱ letters k ] F
word-sum zero F = sym (+-identityʳ (F []))
word-sum (suc k) F = begin
  Tr.Σ (λ a → Tr.Σʷ k (λ w → F (a ∷ w)))             ≈⟨ Tr.Σ-cong (λ a → word-sum k (λ w → F (a ∷ w))) ⟩
  Tr.Σ (λ a → Σ[ vectorsᴱ letters k ] (λ w → F (a ∷ w))) ≈⟨ alphabet-sum (λ a → Σ[ vectorsᴱ letters k ] (λ w → F (a ∷ w))) ⟩
  Σ[ letters ] (λ a → Σ[ vectorsᴱ letters k ] (λ w → F (a ∷ w))) ≈⟨ sym (cons-sum letters k F) ⟩
  Σ[ vectorsᴱ letters (suc k) ] F                       ∎

-- Total weight of cyclic words of length k + 1 = trace of T^(k+1).
cycle-trace : ∀ k → Σ[ vectors q (suc k) ] (cycle-weight (suc k)) ≈ Tr.Σ (λ a → Tr.power T k a a)
cycle-trace k = begin
  Σ[ vectors q (suc k) ] (cycle-weight (suc k))
    ≈⟨ enumeration-independent (vectors q (suc k)) (vectorsᴱ letters (suc k)) (cycle-weight (suc k)) ⟩
  Σ[ vectorsᴱ letters (suc k) ] (cycle-weight (suc k))
    ≈⟨ cons-sum letters k (cycle-weight (suc k)) ⟩
  Σ[ letters ] (λ a → Σ[ vectorsᴱ letters k ] (λ w → cycle-weight (suc k) (a ∷ w)))
    ≈⟨ Σ-cong letters (λ a → Σ-cong (vectorsᴱ letters k) (cycle-chain a)) ⟩
  Σ[ letters ] (λ a → Σ[ vectorsᴱ letters k ] (λ w → Tr.chain T a w a))
    ≈⟨ sym (alphabet-sum (λ a → Σ[ vectorsᴱ letters k ] (λ w → Tr.chain T a w a))) ⟩
  Tr.Σ (λ a → Σ[ vectorsᴱ letters k ] (λ w → Tr.chain T a w a))
    ≈⟨ Tr.Σ-cong (λ a → sym (word-sum k (λ w → Tr.chain T a w a))) ⟩
  Tr.Σ (λ a → Tr.Σʷ k (λ w → Tr.chain T a w a))
    ≈⟨ Tr.cycles T k ⟩
  Tr.Σ (λ a → Tr.power T k a a) ∎
