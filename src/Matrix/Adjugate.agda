{-# OPTIONS --safe --without-K #-}
-- Cofactors and the adjugate over a commutative ring.
--
-- For rows rs and a position k, rs [ k ]≔ v replaces row k by v.
--   * `row-linear`: D(rs [ k ]≔ v) = Σ_j v_j·D(rs [ k ]≔ e_j): the
--     determinant is linear in each row (each term contains exactly one
--     entry of row k, `term-update`).
--   * `repeated-rows`: if the rows are A_{w₁}, …, A_{w_n} for an index word
--     w with a repeated letter, D vanishes (alternation and the sign of a
--     word with a repeated letter, `Sign.sort-alternating`, `ε-repeat`).
-- With cofactors C_kj = D(A [ k ]≔ e_j) and adj A j k = C_kj:
--   (A·adj A)_kk = det A                (`adjugate-diagonal`),
--   (A·adj A)_ik = 0 for i ≠ k          (`adjugate-off`),
-- since row i of A replaces row k: the result is A itself for i = k and
-- has a repeated row otherwise. No division is used.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter XIII, §4, Proposition 4.16 (adjoint matrix).
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Matrix.mul_adjugate` (Mathlib/LinearAlgebra/Matrix/Adjugate.lean).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Adjugate {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; _<_)
open import Data.Fin.Properties using (_≟_; <-cmp)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; allFin; lookup; _[_]≔_)
open import Data.Vec.Properties using (tabulate-allFin; map-[]≔; []≔-lookup; lookup∘update; lookup∘update′; lookup-map)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Matrix.Determinant R
open import Matrix.Determinant.Sign R using (ε; sort-alternating)
open import Matrix.Determinant.Transpose R using (ε-repeat)
open import Algebra.Alternating R using (alt-map)
open import Matrix.Base semiring using (Matrix; _·_; I; delta-right)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

private
  variable m : ℕ

-- The constant row 1 and the unit rows.
one : Row m
one _ = 1#

unit : Fin m → Row m
unit j a = I j a

------------------------------------------------------------------------
-- Linearity in one row.

term-update : ∀ {d} (rs : Vec (Row m) d) k (r : Row m) σ →
  term (rs [ k ]≔ r) σ ≈ r (lookup σ k) * term (rs [ k ]≔ one) σ
term-update (r₀ ∷ rs) Fin.zero r (a ∷ σ) = *-congˡ (sym (*-identityˡ _))
term-update (r₀ ∷ rs) (Fin.suc k) r (a ∷ σ) = trans (*-congˡ (term-update rs k r σ))
  (solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl (r₀ a) (r (lookup σ k)) (term (rs [ k ]≔ one) σ))

row-linear : ∀ {d} (rs : Vec (Row m) d) k (v : Row m) → D (rs [ k ]≔ v) ≈ sum {m} (λ j → v j * D (rs [ k ]≔ unit j))
row-linear {m} rs k v = begin
  box (λ σ → ε σ * term (rs [ k ]≔ v) σ)
    ≈⟨ box-cong (λ σ → *-congˡ (term-update rs k v σ)) ⟩
  box (λ σ → ε σ * (v (lookup σ k) * rest σ))
    ≈⟨ box-cong (λ σ → *-congˡ (*-congʳ (sym (delta-right (lookup σ k) v)))) ⟩
  box (λ σ → ε σ * (sum {m} (λ j → v j * I j (lookup σ k)) * rest σ))
    ≈⟨ box-cong (λ σ → trans (*-congˡ (*-distribʳ-sum {m} (rest σ) (λ j → v j * I j (lookup σ k)))) (*-distribˡ-sum {m} (ε σ) (λ j → (v j * I j (lookup σ k)) * rest σ))) ⟩
  box (λ σ → sum {m} (λ j → ε σ * ((v j * I j (lookup σ k)) * rest σ)))
    ≈⟨ sym (sum-box (λ j σ → ε σ * ((v j * I j (lookup σ k)) * rest σ))) ⟩
  sum {m} (λ j → box (λ σ → ε σ * ((v j * I j (lookup σ k)) * rest σ)))
    ≈⟨ sum-cong-≋ {m} (λ j → trans (box-cong (λ σ → solve 4 (λ e x u t → e :* ((x :* u) :* t) := x :* (e :* (u :* t))) refl (ε σ) (v j) (I j (lookup σ k)) (rest σ)))
                                   (box-scale (v j) (λ σ → ε σ * (I j (lookup σ k) * rest σ)))) ⟩
  sum {m} (λ j → v j * box (λ σ → ε σ * (unit j (lookup σ k) * rest σ)))
    ≈⟨ sum-cong-≋ {m} (λ j → *-congˡ (box-cong (λ σ → *-congˡ (sym (term-update rs k (unit j) σ))))) ⟩
  sum {m} (λ j → v j * D (rs [ k ]≔ unit j)) ∎
  where
  rest = term (rs [ k ]≔ one)

------------------------------------------------------------------------
-- Repeated rows.

repeated-rows : ∀ {n k} (A : Fin k → Row m) (w : Vec (Fin k) n) {i j} → i < j → lookup w i P.≡ lookup w j →
  D (map A w) ≈ 0#
repeated-rows {n = n} A w i<j eq = begin
  D (map A w)                    ≈⟨ sort-alternating (alt-map A (D-alternating n)) w ⟩
  ε w * D (map A (sort′ w))      ≈⟨ *-congʳ (ε-repeat w i<j eq) ⟩
  0# * D (map A (sort′ w))       ≈⟨ zeroˡ _ ⟩
  0#                             ∎
  where open import Matrix.Determinant.Sign R using () renaming (sort to sort′)

------------------------------------------------------------------------
-- The adjugate.

adj : ∀ {n} → Matrix n n → Matrix n n
adj A j k = D (tabulate A [ k ]≔ unit j)

private
  -- Row k of A replaced by row i of A.
  replaced : ∀ {n} (A : Matrix n n) i k → (A · adj A) i k ≈ D (tabulate A [ k ]≔ A i)
  replaced {n} A i k = sym (row-linear (tabulate A) k (A i))

adjugate-diagonal : ∀ {n} (A : Matrix n n) k → (A · adj A) k k ≈ det A
adjugate-diagonal A k = trans (replaced A k k)
  (reflexive (P.cong D (P.trans (P.cong (tabulate A [ k ]≔_) (P.sym (lookup-tabulate A k))) ([]≔-lookup (tabulate A) k))))
  where open import Data.Vec.Properties using () renaming (lookup∘tabulate to lookup-tabulate)

adjugate-off : ∀ {n} (A : Matrix n n) i k → i P.≢ k → (A · adj A) i k ≈ 0#
adjugate-off {n} A i k i≢k = trans (replaced A i k) (trans (reflexive (P.cong D rows)) vanish)
  where
  w = allFin n [ k ]≔ i
  rows : tabulate A [ k ]≔ A i P.≡ map A w
  rows = P.trans (P.cong (_[ k ]≔ A i) (tabulate-allFin A)) (P.sym (map-[]≔ A (allFin n) k))
  at-k : lookup w k P.≡ i
  at-k = lookup∘update k (allFin n) i
  at-i : lookup w i P.≡ i
  at-i = P.trans (lookup∘update′ i≢k (allFin n) i) (Data.Vec.Properties.lookup-allFin i)
    where import Data.Vec.Properties
  vanish : D (map A w) ≈ 0#
  vanish with <-cmp i k
  ... | tri< i<k _ _ = repeated-rows A w i<k (P.trans at-i (P.sym at-k))
  ... | tri≈ _ e _ = Data.Empty.⊥-elim (i≢k e)
    where import Data.Empty
  ... | tri> _ _ k<i = repeated-rows A w k<i (P.trans at-k (P.sym at-i))
