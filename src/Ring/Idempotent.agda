------------------------------------------------------------------------
-- Idempotents of a commutative ring
--
-- e is idempotent if e e = e.  Then
--
--   * complement     : 1 − e is idempotent and e (1 − e) = 0;
--   * product        : products of idempotents are idempotent;
--   * orthogonal-sum : if e f = 0 then e + f is idempotent;
--   * join           : e + f − e f is idempotent (the "union");
--   * split          : every x equals e x + (1 − e) x, with the two parts
--                      annihilated by 1 − e and e respectively, i.e.
--                      R ≅ eR × (1 − e)R as R-modules.
--
-- Idempotents form a Boolean algebra under (e f, e + f − e f, 1 − e).
--
-- Reference: M. F. Atiyah and I. G. Macdonald, "Introduction to
-- Commutative Algebra", Chapter 1, Exercise 22 (idempotents and product
-- decompositions); The Stacks Project, Algebra chapter (idempotents
-- correspond to open and closed subsets of Spec R).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Ring.Idempotent {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

Idempotent : Carrier → Set ℓ
Idempotent e = e * e ≈ e

complement : ∀ {e} → Idempotent e → Idempotent (1# - e) × e * (1# - e) ≈ 0#
complement {e} ee = (begin
    (1# - e) * (1# - e)   ≈⟨ solve 1 (λ e → (con (+ 1) :- e) :* (con (+ 1) :- e)
                                  := con (+ 1) :- e :- e :+ e :* e) refl e ⟩
    1# - e - e + e * e    ≈⟨ +-cong refl ee ⟩
    1# - e - e + e        ≈⟨ solve 1 (λ e → con (+ 1) :- e :- e :+ e := con (+ 1) :- e) refl e ⟩
    1# - e                ∎) ,
  (begin
    e * (1# - e)          ≈⟨ solve 1 (λ e → e :* (con (+ 1) :- e) := e :- e :* e) refl e ⟩
    e - e * e             ≈⟨ +-cong refl (-‿cong ee) ⟩
    e - e                 ≈⟨ -‿inverseʳ e ⟩
    0#                    ∎)

product : ∀ {e f} → Idempotent e → Idempotent f → Idempotent (e * f)
product {e} {f} ee ff = begin
  (e * f) * (e * f)   ≈⟨ solve 2 (λ e f → (e :* f) :* (e :* f) := (e :* e) :* (f :* f)) refl e f ⟩
  (e * e) * (f * f)   ≈⟨ *-cong ee ff ⟩
  e * f               ∎

orthogonal-sum : ∀ {e f} → Idempotent e → Idempotent f → e * f ≈ 0# → Idempotent (e + f)
orthogonal-sum {e} {f} ee ff ef = begin
  (e + f) * (e + f)              ≈⟨ solve 2 (λ e f → (e :+ f) :* (e :+ f)
                                      := e :* e :+ f :* f :+ (e :* f :+ e :* f)) refl e f ⟩
  e * e + f * f + (e * f + e * f) ≈⟨ +-cong (+-cong ee ff) (+-cong ef ef) ⟩
  e + f + (0# + 0#)              ≈⟨ trans (+-cong refl (+-identityˡ 0#)) (+-identityʳ _) ⟩
  e + f                          ∎

idempotent-cong : ∀ {x y} → x ≈ y → Idempotent x → Idempotent y
idempotent-cong {x} {y} x≈y xx = begin
  y * y   ≈⟨ *-cong (sym x≈y) (sym x≈y) ⟩
  x * x   ≈⟨ xx ⟩
  x       ≈⟨ x≈y ⟩
  y       ∎

-- e + f − e f = 1 − (1 − e)(1 − f): the complement of a product of
-- complements.
join : ∀ {e f} → Idempotent e → Idempotent f → Idempotent (e + f - e * f)
join {e} {f} ee ff = idempotent-cong
  (solve 2 (λ e f → con (+ 1) :- (con (+ 1) :- e) :* (con (+ 1) :- f)
                  := e :+ f :- e :* f) refl e f)
  (proj₁ (complement (product (proj₁ (complement ee)) (proj₁ (complement ff)))))
  where open import Data.Product.Base using (proj₁)

split : ∀ {e} → Idempotent e → ∀ x →
        x ≈ e * x + (1# - e) * x × (1# - e) * (e * x) ≈ 0# × e * ((1# - e) * x) ≈ 0#
split {e} ee x =
  solve 2 (λ e x → x := e :* x :+ (con (+ 1) :- e) :* x) refl e x ,
  trans (solve 2 (λ e x → (con (+ 1) :- e) :* (e :* x) := (e :* (con (+ 1) :- e)) :* x) refl e x)
        (trans (*-cong e1e refl) (zeroˡ x)) ,
  trans (solve 2 (λ e x → e :* ((con (+ 1) :- e) :* x) := (e :* (con (+ 1) :- e)) :* x) refl e x)
        (trans (*-cong e1e refl) (zeroˡ x))
  where
  open import Data.Product.Base using (proj₂)
  e1e = proj₂ (complement ee)
