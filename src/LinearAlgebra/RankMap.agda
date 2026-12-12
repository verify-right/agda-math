{-# OPTIONS --safe --without-K #-}
-- Rank is preserved by ring homomorphisms between finite fields.
--
-- Let φ : F → F′ preserve 0, 1, + and · (F, F′ fields on Fin q, Fin q′).
-- Applied entrywise, φ preserves dot products (`map-dot`), hence matrix
-- products. Mapping the split factorization of A
-- (`RankTranspose.Split`: A = C·E, D·A·P = I_k) gives
--   φA = φC·φE      ⇒ rank φA ≤ k (columns of φC),
--   φD·φA·φP = I_k  ⇒ k ≤ rank φA,
-- so rank φA = k = rank A (`rank-map`).
-- Constructive finite-field counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/Rank.lean, `rank_map`
--   (there for field homomorphisms between arbitrary fields).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankMap {q q′ : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {_⊕′_ _⊗′_ : Fin q′ → Fin q′ → Fin q′} {⊖′_ : Fin q′ → Fin q′} {𝟘′ 𝟙′ : Fin q′}
  (isField′ : IsCommutativeRing _≡_ _⊕′_ _⊗′_ ⊖′_ 𝟘′ 𝟙′)
  (inverse′ : ∀ x → x ≢ 𝟘′ → ∃ λ y → x ⊗′ y ≡ 𝟙′)
  (nontrivial′ : 𝟙′ ≢ 𝟘′)
  (φ : Fin q → Fin q′)
  (φ-0 : φ 𝟘 ≡ 𝟘′) (φ-1 : φ 𝟙 ≡ 𝟙′)
  (φ-+ : ∀ a b → φ (a ⊕ b) ≡ φ a ⊕′ φ b) (φ-* : ∀ a b → φ (a ⊗ b) ≡ φ a ⊗′ φ b)
  where

open import Data.Nat.Base using (zero; suc; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import LinearAlgebra.Elimination isField _≟_ inverse as E
import LinearAlgebra.Elimination isField′ _≟_ inverse′ as E′
import LinearAlgebra.RankTranspose isField inverse nontrivial as T
import LinearAlgebra.RankTranspose isField′ inverse′ nontrivial′ as T′
import LinearAlgebra.ImageCount isField inverse nontrivial as I
import LinearAlgebra.ImageCount isField′ inverse′ nontrivial′ as I′
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid E′.Field) using (sum-cong-≋)
import LinearAlgebra.RankMono isField′ inverse′ nontrivial′ as M′

-- Entrywise image.
map : ∀ {m n} → E.Matrix m n → E′.Matrix m n
map A i j = φ (A i j)

map-dot : ∀ {n} (r x : E.Row n) → φ (E.dot r x) ≡ E′.dot (λ j → φ (r j)) (λ j → φ (x j))
map-dot {zero} r x = φ-0
map-dot {suc n} r x = trans (φ-+ _ _) (cong₂ _⊕′_ (φ-* _ _) (map-dot (λ j → r (Fin.suc j)) (λ j → x (Fin.suc j))))

map-∙ : ∀ {m n p} (A : E.Matrix m n) (B : E.Matrix n p) i j → map (A I.∙ B) i j ≡ (map A I′.∙ map B) i j
map-∙ A B i j = map-dot (A i) (λ l → B l j)

map-Id : ∀ k i j → φ (T.Id k i j) ≡ T′.Id k i j
map-Id k i j with does (i ≟ j)
... | Data.Bool.Base.true = φ-1
  where import Data.Bool.Base
... | Data.Bool.Base.false = φ-0
  where import Data.Bool.Base

rank-map : ∀ {m n} (A : E.Matrix m n) → E′.Solve.rank (map A) ≡ E.Solve.rank A
rank-map A = trans (≤-antisym upper lower) (sym S.rank-pivots)
  where
  module S = T.Split A
  upper : E′.Solve.rank (map A) ≤ S.k
  upper = ≤-trans (≤-reflexive (T′.rank-cong (λ i j → trans (cong φ (S.A≡CE i j)) (map-∙ S.C S.E i j))))
    (≤-trans (I′.Product.rank-productʳ (map S.C) (map S.E)) (T′.rank≤columns (map S.C)))
  chain : ∀ i l → T′.Id S.k i l ≡ ((map S.D I′.∙ map A) I′.∙ map S.P) i l
  chain i l = trans (sym (map-Id S.k i l)) (trans (cong φ (S.I≡DAP i l))
    (trans (map-∙ (S.D I.∙ A) S.P i l) (sum-cong-≋ (λ j → cong (λ v → CommutativeRing._*_ E′.Field v (φ (S.P j l))) (map-∙ S.D A i j)))))
  lower : S.k ≤ E′.Solve.rank (map A)
  lower = ≤-trans (≤-reflexive (sym (T′.rank-identity S.k)))
    (≤-trans (≤-reflexive (T′.rank-cong chain))
      (≤-trans (I′.Product.rank-productʳ (map S.D I′.∙ map A) (map S.P)) (M′.rank-product (map S.D) (map A))))
