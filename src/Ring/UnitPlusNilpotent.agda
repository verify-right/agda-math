------------------------------------------------------------------------
-- A unit plus a nilpotent element is a unit
--
-- If u v = 1 and nᵏ = 0, put m = n · (−v), which is nilpotent
-- (Ring.Nilpotent.nilpotent-*).  Then u + n = u (1 − m), and
-- 1 − m has the inverse 1 + m + ⋯ + m^(k−1) (Ring.Nilpotent.one-sub-
-- inverse), so (u + n) · (geom k m · v) = 1 (`unit-plus-nilpotent`).
--
-- Reference: M. F. Atiyah and I. G. Macdonald, "Introduction to
-- Commutative Algebra", Chapter 1, Exercise 1.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Ring.UnitPlusNilpotent {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
open import Ring.Nilpotent R using (Nilpotent; geom; one-sub-inverse; nilpotent-*)

private
  -- u + n = u (1 − n(−v)) when u v = 1.
  factor : ∀ u v n → u * v ≈ 1# → u + n ≈ u * (1# - n * (- v))
  factor u v n uv = begin
    u + n                       ≈⟨ +-cong refl (sym (trans (*-cong refl uv) (*-identityʳ n))) ⟩
    u + n * (u * v)             ≈⟨ solve 3 (λ u v n → u :+ n :* (u :* v)
                                      := u :* (con (+ 1) :- n :* (:- v))) refl u v n ⟩
    u * (1# - n * (- v))        ∎

  regroup : ∀ u v a g → u * a * (g * v) ≈ (u * v) * (a * g)
  regroup = solve 4 (λ u v a g → u :* a :* (g :* v) := (u :* v) :* (a :* g)) refl

unit-plus-nilpotent : ∀ {u v n} → u * v ≈ 1# → ((k , nk) : Nilpotent n) →
  (u + n) * (geom k (n * (- v)) * v) ≈ 1#
unit-plus-nilpotent {u} {v} {n} uv (k , nk) = begin
  (u + n) * (g * v)                 ≈⟨ *-cong (factor u v n uv) refl ⟩
  u * (1# - m) * (g * v)            ≈⟨ regroup u v (1# - m) g ⟩
  (u * v) * ((1# - m) * g)          ≈⟨ *-cong uv (one-sub-inverse (k , nilpotent-* (- v) (k , nk))) ⟩
  1# * 1#                           ≈⟨ *-identityˡ 1# ⟩
  1#                                ∎
  where
  m = n * (- v)
  g = geom k m
