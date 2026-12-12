{-# OPTIONS --safe --without-K #-}
-- Determinants of triangular matrices.
--
-- If M(i, j) = 0 whenever j < i (upper triangular), then
--   det M = ∏ᵢ M(i, i)                                        (`upper`);
-- by transposition the same holds for lower triangular matrices (`lower`),
-- and a unitriangular matrix has determinant 1 (`unitriangular`).
-- Proof: induction on the size with the first-column expansion
-- `Matrix.Determinant.Block.det-block`; the minor of a triangular matrix is
-- triangular.
-- Reference: S. Lang, Algebra, revised 3rd ed., Chapter XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.Triangular {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; _<_)
open import Data.Nat.Base using (s≤s; z≤n)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix)
open import Matrix.Determinant R using (det; det-identity)
open import Matrix.Determinant.Block R using (det-block)
open import Matrix.Determinant.Transpose R using (det-transpose)

-- ∏ᵢ f i.
prod : ∀ {n} → (Fin n → Carrier) → Carrier
prod {zero} f = 1#
prod {suc n} f = f Fin.zero * prod (λ i → f (Fin.suc i))

private
  prod-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → prod f ≈ prod g
  prod-cong {zero} e = refl
  prod-cong {suc n} e = *-cong (e Fin.zero) (prod-cong (λ i → e (Fin.suc i)))

  prod-one : ∀ {n} {f : Fin n → Carrier} → (∀ i → f i ≈ 1#) → prod f ≈ 1#
  prod-one {zero} e = refl
  prod-one {suc n} e = trans (*-cong (e Fin.zero) (prod-one (λ i → e (Fin.suc i)))) (*-identityˡ 1#)

upper : ∀ {n} (M : Matrix n n) → (∀ i j → j < i → M i j ≈ 0#) → det M ≈ prod (λ i → M i i)
upper {zero} M _ = det-identity 0
upper {suc n} M tri = begin
  det M                                                          ≈⟨ det-block M (λ i → tri (Fin.suc i) Fin.zero (s≤s z≤n)) ⟩
  M Fin.zero Fin.zero * det (λ i j → M (Fin.suc i) (Fin.suc j))  ≈⟨ *-congˡ (upper (λ i j → M (Fin.suc i) (Fin.suc j)) (λ i j j<i → tri (Fin.suc i) (Fin.suc j) (s≤s j<i))) ⟩
  prod (λ i → M i i) ∎

lower : ∀ {n} (M : Matrix n n) → (∀ i j → i < j → M i j ≈ 0#) → det M ≈ prod (λ i → M i i)
lower M tri = trans (sym (det-transpose M)) (upper (λ i j → M j i) (λ i j j<i → tri j i j<i))

unitriangular : ∀ {n} (M : Matrix n n) → (∀ i j → j < i → M i j ≈ 0#) → (∀ i → M i i ≈ 1#) → det M ≈ 1#
unitriangular M tri one = trans (upper M tri) (prod-one one)
