------------------------------------------------------------------------
-- The Heisenberg group over a commutative ring
--
-- H(R) = R³ with  (a, b, c) · (a′, b′, c′) = (a + a′, b + b′, c + c′ + a b′),
-- the group of upper unitriangular 3 × 3 matrices [[1, a, c], [0, 1, b],
-- [0, 0, 1]].  Proved:
--
--   * assoc, identityˡ/ʳ, inverseˡ/ʳ : H(R) is a group, with
--     (a, b, c)⁻¹ = (−a, −b, a b − c);
--   * commutator : [x, y] = x y x⁻¹ y⁻¹ = (0, 0, a b′ − a′ b), so the
--     commutator lies in the centre {(0, 0, c)} (`central`) and H(R) is
--     nilpotent of class ≤ 2.
--
-- Over ℤ/p this is the finite Heisenberg group of order p³ underlying
-- the Weil representation and finite Fourier analysis.
--
-- Reference: D. S. Dummit and R. M. Foote, "Abstract Algebra", 3rd ed.,
-- §2.1 Exercise 11 and §6.1 (the Heisenberg group, nilpotency class 2).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Group.Heisenberg {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

record H : Set c where
  constructor ⟨_,_,_⟩
  field a b z : Carrier
open H public

infix 4 _≋_
_≋_ : H → H → Set ℓ
x ≋ y = (a x ≈ a y) × (b x ≈ b y) × (z x ≈ z y)

infixl 7 _·_
_·_ : H → H → H
⟨ a , b , z ⟩ · ⟨ a′ , b′ , z′ ⟩ = ⟨ a + a′ , b + b′ , z + z′ + a * b′ ⟩

e : H
e = ⟨ 0# , 0# , 0# ⟩

inv : H → H
inv ⟨ a , b , z ⟩ = ⟨ - a , - b , a * b - z ⟩

assoc : ∀ x y w → ((x · y) · w) ≋ (x · (y · w))
assoc ⟨ a , b , z ⟩ ⟨ a′ , b′ , z′ ⟩ ⟨ a″ , b″ , z″ ⟩ =
  +-assoc a a′ a″ , +-assoc b b′ b″ ,
  solve 9 (λ a b z a′ b′ z′ a″ b″ z″ →
      z :+ z′ :+ a :* b′ :+ z″ :+ (a :+ a′) :* b″
    := z :+ (z′ :+ z″ :+ a′ :* b″) :+ a :* (b′ :+ b″))
    refl a b z a′ b′ z′ a″ b″ z″

identityˡ : ∀ x → (e · x) ≋ x
identityˡ ⟨ a , b , z ⟩ = +-identityˡ a , +-identityˡ b ,
  solve 3 (λ a b z → con (+ 0) :+ z :+ con (+ 0) :* b := z) refl a b z

identityʳ : ∀ x → (x · e) ≋ x
identityʳ ⟨ a , b , z ⟩ = +-identityʳ a , +-identityʳ b ,
  solve 3 (λ a b z → z :+ con (+ 0) :+ a :* con (+ 0) := z) refl a b z

inverseˡ : ∀ x → (inv x · x) ≋ e
inverseˡ ⟨ a , b , z ⟩ = -‿inverseˡ a , -‿inverseˡ b ,
  solve 3 (λ a b z → a :* b :- z :+ z :+ (:- a) :* b := con (+ 0)) refl a b z

inverseʳ : ∀ x → (x · inv x) ≋ e
inverseʳ ⟨ a , b , z ⟩ = -‿inverseʳ a , -‿inverseʳ b ,
  solve 3 (λ a b z → z :+ (a :* b :- z) :+ a :* (:- b) := con (+ 0)) refl a b z

commutator : ∀ x y →
  (x · y · inv x · inv y) ≋ ⟨ 0# , 0# , a x * b y - a y * b x ⟩
commutator ⟨ a , b , z ⟩ ⟨ a′ , b′ , z′ ⟩ =
  solve 2 (λ a a′ → a :+ a′ :+ (:- a) :+ (:- a′) := con (+ 0)) refl a a′ ,
  solve 2 (λ b b′ → b :+ b′ :+ (:- b) :+ (:- b′) := con (+ 0)) refl b b′ ,
  solve 6 (λ a b z a′ b′ z′ →
      z :+ z′ :+ a :* b′ :+ (a :* b :- z) :+ (a :+ a′) :* (:- b)
        :+ (a′ :* b′ :- z′) :+ (a :+ a′ :+ (:- a)) :* (:- b′)
    := a :* b′ :- a′ :* b) refl a b z a′ b′ z′

central : ∀ w x → (⟨ 0# , 0# , w ⟩ · x) ≋ (x · ⟨ 0# , 0# , w ⟩)
central w ⟨ a , b , z ⟩ =
  +-comm 0# a , +-comm 0# b ,
  solve 4 (λ w a b z → w :+ z :+ con (+ 0) :* b := z :+ w :+ a :* con (+ 0)) refl w a b z
