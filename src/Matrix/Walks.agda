{-# OPTIONS --safe --without-K #-}
-- Powers of a matrix are sums over walks, over any semiring.
--
-- A walk i → v₁ → ⋯ → v_k has the weight A(i, v₁)·A(v₁, v₂)⋯A(v_{k−1}, v_k).
-- With a last factor B(v_k, j),
--   (Aᵏ · B)(i, j) = Σ over v ∈ Vᵏ of the weight of i → v₁ → ⋯ → v_k times B(v_k, j)   (`power-walks`).
-- For B = I this is Aᵏ (`power-walks-I`); for B = A it is a sum over walks with k + 1 steps.
-- The semiring decides the meaning: over ℕ the sum counts walks, over Bool it
-- tells whether a walk exists, over (min, +) it is the least weight of a walk.
-- Commutativity of the product is not needed.
-- Reference: M. Gondran, M. Minoux, Graphs, Dioids and Semirings, Springer,
--   2008, https://doi.org/10.1007/978-0-387-75450-5.
-- Lean: SimpleGraph.adjMatrix_pow_apply_eq_card_walk (Mathlib,
--   Combinatorics/SimpleGraph/AdjMatrix.lean) is the case of 0/1 matrices.
open import Algebra.Bundles using (Semiring)
module Matrix.Walks {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Algebra.WordSum as WordSum using (IsWordSum)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Matrix.Semiring R public
import Algebra.Properties.Semiring.Exp as Exp

infixr 8 _^_
_^_ : ∀ {n} → Matrix n n → ℕ → Matrix n n
_^_ {n} = Exp._^_ (semiring n)

^-+ : ∀ {n} (A : Matrix n n) a b → A ^ (a ℕ.+ b) ≋ A ^ a · A ^ b
^-+ {n} = Exp.^-homo-* (semiring n)

-- The sum over all words of k vertices.
sumV : ∀ {n} k → (Vec (Fin n) k → Carrier) → Carrier
sumV zero f = f []
sumV (suc k) f = sum (λ a → sumV k (λ v → f (a ∷ v)))

sumV-rules : ∀ {n} → IsWordSum setoid [] (_∷_ {A = Fin n}) (λ _ → sum) sumV
sumV-rules = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

private module Words {n} = WordSum.Laws setoid (sumV-rules {n}) (λ _ → sum-cong-≋)

sumV-cong : ∀ {n} k {f g : Vec (Fin n) k → Carrier} → (∀ v → f v ≈ g v) → sumV k f ≈ sumV k g
sumV-cong = Words.cong

weight : ∀ {m n k} → Matrix n n → Matrix n m → Fin n → Vec (Fin n) k → Fin m → Carrier
weight A B i [] j = B i j
weight A B i (a ∷ v) j = A i a * weight A B a v j

power-walks : ∀ {m n} (A : Matrix n n) (B : Matrix n m) k i j → (A ^ k · B) i j ≈ sumV k (λ v → weight A B i v j)
power-walks A B zero i j = ·-identityˡ B i j
power-walks A B (suc k) i j = trans (·-assoc A (A ^ k) B i j)
  (sum-cong-≋ (λ a → trans (*-congˡ (power-walks A B k a j))
    (Words.image (A i a *_) *-congˡ (λ _ → *-distribˡ-sum (A i a)) k (λ v → weight A B a v j))))

power-walks-I : ∀ {n} (A : Matrix n n) k i j → (A ^ k) i j ≈ sumV k (λ v → weight A I i v j)
power-walks-I A k i j = trans (sym (·-identityʳ (A ^ k) i j)) (power-walks A I k i j)
