{-# OPTIONS --safe --without-K #-}
-- The common fixed space of finitely many matrices.
--
-- For square matrices A₀, …, A_{g−1} over a discrete field, v is fixed
-- by all of them iff it lies in the kernel of the stacked matrix whose
-- block i is A_i − I (`fixed→kernel`, `kernel→fixed`). Elimination of the
-- stack (`Basis`, i.e. `Elimination.Solve`) therefore parametrizes the
-- common fixed space by F^nullity. A vector fixed by A and B is fixed by
-- AB (`fixed-compose`), so the fixed space of the generators is fixed by
-- every product of them: it is the space of invariants of the generated
-- monoid.
-- Constructive finite counterpart of the generator criterion in OpenAI math
--   (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Groups/RSys/Invariants.lean,
--   `isInvariant_iff_gen` (there for complex matrices with a rationality
--   condition; here over any discrete field).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.CommonFixed {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine) renaming (_≟_ to _≟ᶠ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (if_then_else_)
open import Data.Vec.Functional using (tail)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; *-comm; zeroʳ; +-identityˡ; +-identityʳ; *-identityʳ; -‿inverseʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_; con)
import Data.Integer.Base as ℤ

-- v is fixed by M.
Fixed : ∀ {n} → Matrix n n → Row n → Set
Fixed M v = ∀ j → dot (M j) v ≡ v j

private
  unit : ∀ {n} → Fin n → Row n
  unit k l = if does (l ≟ᶠ k) then 1# else 0#

  dot-unit : ∀ {n} (k : Fin n) (x : Row n) → dot (unit k) x ≡ x k
  dot-unit {suc n} Fin.zero x = trans (cong₂ _+_ (trans (*-comm _ _) (*-identityʳ _))
    (trans (sum-cong-≋ {n} (λ l → trans (*-comm _ _) (zeroʳ _))) (zeros n))) (+-identityʳ _)
  dot-unit {suc n} (Fin.suc k) x = trans (cong₂ _+_ (trans (*-comm _ _) (zeroʳ _)) (dot-unit k (tail x))) (+-identityˡ _)

  -- dot (r − s) x = dot r x − dot s x.
  dot-sub : ∀ {n} (r s x : Row n) → dot (λ k → r k + - s k) x ≡ dot r x + - dot s x
  dot-sub r s x = trans (dot-add r (λ k → - s k) x)
    (cong (dot r x +_) (trans dot-cong′ (trans (dot-scale (- 1#) s x) (solve 1 (λ t → con ℤ.-[1+ 0 ] :* t := :- t) refl (dot s x)))))
    where
    dot-cong′ : dot (λ k → - s k) x ≡ dot (λ k → - 1# * s k) x
    dot-cong′ = sum-cong-≋ (λ k → cong (_* x k) (solve 1 (λ t → :- t := con ℤ.-[1+ 0 ] :* t) refl (s k)))

  zero-diff : ∀ {a b} → a + - b ≡ 0# → a ≡ b
  zero-diff {a} {b} e = trans (solve 2 (λ a b → a := (a :+ :- b) :+ b) refl a b) (trans (cong (_+ b) e) (+-identityˡ b))

-- Block i of the stack is A_i − I.
stack : ∀ {g n} → (Fin g → Matrix n n) → Matrix (g ℕ.* n) n
stack {g} {n} As r k = As (proj₁ (remQuot {g} n r)) (proj₂ (remQuot {g} n r)) k + - unit (proj₂ (remQuot {g} n r)) k

fixed→kernel : ∀ {g n} (As : Fin g → Matrix n n) v → (∀ i → Fixed (As i) v) → Kernel (stack As) v
fixed→kernel {g} {n} As v fix r = trans (dot-sub (As i j) (unit j) v)
  (trans (cong₂ (λ a b → a + - b) (fix i j) (dot-unit j v)) (-‿inverseʳ (v j)))
  where
  i = proj₁ (remQuot {g} n r)
  j = proj₂ (remQuot {g} n r)

kernel→fixed : ∀ {g n} (As : Fin g → Matrix n n) v → Kernel (stack As) v → ∀ i → Fixed (As i) v
kernel→fixed {g} {n} As v ker i j = zero-diff (begin
  dot (As i j) v + - v j                      ≡⟨ cong (λ t → dot (As i j) v + - t) (sym (dot-unit j v)) ⟩
  dot (As i j) v + - dot (unit j) v           ≡⟨ sym (dot-sub (As i j) (unit j) v) ⟩
  dot (λ k → As i j k + - unit j k) v         ≡⟨ cong (λ p → dot (λ k → As (proj₁ p) (proj₂ p) k + - unit (proj₂ p) k) v) (sym (remQuot-combine {n = g} {k = n} i j)) ⟩
  dot (stack As (combine i j)) v              ≡⟨ ker (combine i j) ⟩
  0#                                          ∎)
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- Fixed by A and B ⇒ fixed by AB.
_·_ : ∀ {n} → Matrix n n → Matrix n n → Matrix n n
(M · N) j k = dot (M j) (λ l → N l k)

fixed-compose : ∀ {n} (M N : Matrix n n) v → Fixed M v → Fixed N v → Fixed (M · N) v
fixed-compose M N v fM fN j = trans (sym (dot-dot (M j) N v)) (trans (dot-cong (M j) fN) (fM j))

-- Parametrization of the common fixed space (nullity, generate, coordinates, …).
module Basis {g n} (As : Fin g → Matrix n n) = Solve (stack As)
