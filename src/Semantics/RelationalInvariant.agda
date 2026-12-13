{-# OPTIONS --safe --without-K #-}
-- Polynomial invariants of transition relations over 𝔽_q.
--
-- A relational system has k state variables, a transition relation given
-- by polynomial equations R₁(x, y) = … = R_m(x, y) = 0 on a state x and a
-- successor y (term lists in k + k variables), an initial state x₀, an
-- invariant I₁, …, I_s and a safety polynomial P. A functional update T is
-- the case Rⱼ = yⱼ − Tⱼ(x), and a relation may be nondeterministic.
-- `Reach` is the least set containing x₀ and closed under the relation.
-- The invariant is inductive (`Verified`) if
--   (init)     Iᵣ(x₀) = 0,
--   (preserve) Iᵣ(y) = 0 whenever I(x) = 0 and R(x, y) = 0,
--   (safe)     P(x) = 0 whenever I(x) = 0.
-- Preservation is a consequence problem in 2k variables: the generators
-- are Iᵣ(x) and Rⱼ(x, y), the target is Iᵣ(y). A finite-field certificate
-- (`Certificate.FiniteNullstellensatz`) for each of them proves
-- preservation (`verified`), and `Certificate.FiniteNullstellensatz.decide`
-- returns a counterexample pair (x, y) otherwise.
-- Reference: Z. Manna and A. Pnueli, Temporal Verification of Reactive
--   Systems: Safety, Springer, 1995, Chapter 1 (invariance rule).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Semantics.RelationalInvariant {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc; _+_)
import Data.Fin.Base as F
open import Data.Vec.Base as Vec using (Vec; []; _∷_; _++_; replicate)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Certificate.Macaulay isField using (Ring; Exp; mono; SPoly; evalS)
open import Certificate.FiniteNullstellensatz isField inverse 1≢0 using (Certificate; sound)
open CommutativeRing Ring using (_*_; 0#; 1#; *-assoc; *-identityˡ; *-identityʳ)
  renaming (_+_ to _⊞_)

----------------------------------------------------------------------
-- Embedding k variables into 2k variables

private
  mono-zero : ∀ {n} (y : Vec (Fin q) n) → mono (replicate n 0) y ≡ 1#
  mono-zero [] = refl
  mono-zero (y ∷ ys) = trans (cong (1# *_) (mono-zero ys)) (*-identityˡ 1#)

  mono-++ : ∀ {m n} (α : Exp m) (β : Exp n) (x : Vec (Fin q) m) (y : Vec (Fin q) n) →
    mono (α ++ β) (x ++ y) ≡ mono α x * mono β y
  mono-++ [] β [] y = sym (*-identityˡ _)
  mono-++ (a ∷ α) β (x ∷ xs) y = trans (cong (_ *_) (mono-++ α β xs y)) (sym (*-assoc _ _ _))

-- p(x) as a polynomial in (x, y), and p(y).
liftL : ∀ {k} → SPoly k → SPoly (k + k)
liftL [] = []
liftL {k} ((c , α) ∷ p) = (c , α ++ replicate k 0) ∷ liftL p

liftR : ∀ {k} → SPoly k → SPoly (k + k)
liftR [] = []
liftR {k} ((c , α) ∷ p) = (c , replicate k 0 ++ α) ∷ liftR p

eval-liftL : ∀ {k} (p : SPoly k) (x y : Vec (Fin q) k) → evalS (liftL p) (x ++ y) ≡ evalS p x
eval-liftL [] x y = refl
eval-liftL {k} ((c , α) ∷ p) x y = cong₂ _⊞_ (cong (c *_) (trans (mono-++ α (replicate k 0) x y) (trans (cong (mono α x *_) (mono-zero y)) (*-identityʳ _)))) (eval-liftL p x y)

eval-liftR : ∀ {k} (p : SPoly k) (x y : Vec (Fin q) k) → evalS (liftR p) (x ++ y) ≡ evalS p y
eval-liftR [] x y = refl
eval-liftR {k} ((c , α) ∷ p) x y = cong₂ _⊞_ (cong (c *_) (trans (mono-++ (replicate k 0) α x y) (trans (cong (_* mono α y) (mono-zero x)) (*-identityˡ _)))) (eval-liftR p x y)

----------------------------------------------------------------------
-- Generators: the invariant on x, then the relation

gens : ∀ {K m} n → (Fin n → SPoly K) → (Fin m → SPoly K) → Fin (n + m) → SPoly K
gens zero F′ R j = R j
gens (suc n) F′ R F.zero = F′ F.zero
gens (suc n) F′ R (F.suc i) = gens n (F′ ∘ F.suc) R i

gens-zero : ∀ {K m} n (F′ : Fin n → SPoly K) (R : Fin m → SPoly K) (z : Vec (Fin q) K) →
  (∀ r → evalS (F′ r) z ≡ 0#) → (∀ j → evalS (R j) z ≡ 0#) → ∀ i → evalS (gens n F′ R i) z ≡ 0#
gens-zero zero F′ R z hF hR j = hR j
gens-zero (suc n) F′ R z hF hR F.zero = hF F.zero
gens-zero (suc n) F′ R z hF hR (F.suc i) = gens-zero n (F′ ∘ F.suc) R z (hF ∘ F.suc) hR i

module Relational {k s m : ℕ} (R : Fin m → SPoly (k + k)) (x₀ : Vec (Fin q) k) (I : Fin s → SPoly k) (P : SPoly k) where

  Inv : Vec (Fin q) k → Set
  Inv x = ∀ r → evalS (I r) x ≡ 0#

  Rel : Vec (Fin q) k → Vec (Fin q) k → Set
  Rel x y = ∀ j → evalS (R j) (x ++ y) ≡ 0#

  Safe : Vec (Fin q) k → Set
  Safe x = evalS P x ≡ 0#

  data Reach : Vec (Fin q) k → Set where
    start : Reach x₀
    move : ∀ {x y} → Reach x → Rel x y → Reach y

  record Verified : Set where
    field
      init : Inv x₀
      preserve : ∀ x y → Inv x → Rel x y → Inv y
      safe : ∀ x → Inv x → Safe x

  reach-inv : Verified → ∀ {x} → Reach x → Inv x
  reach-inv v start = Verified.init v
  reach-inv v (move {x} {y} rx rel) = Verified.preserve v x y (reach-inv v rx) rel

  reach-safe : Verified → ∀ {x} → Reach x → Safe x
  reach-safe v {x} rx = Verified.safe v x (reach-inv v rx)

  -- Generators of the preservation problem in (x, y).
  Gens : Fin (s + m) → SPoly (k + k)
  Gens = gens s (λ r → liftL (I r)) R

  record Certificates : Set where
    field
      init : Inv x₀
      preserve : ∀ r → Certificate Gens (liftR (I r))
      safe : Certificate I P

  verified : Certificates → Verified
  verified c = record
    { init = Certificates.init c
    ; preserve = λ x y inv rel r → trans (sym (eval-liftR (I r) x y))
        (sound Gens (liftR (I r)) (Certificates.preserve c r) (x ++ y)
          (gens-zero s (λ r → liftL (I r)) R (x ++ y) (λ r → trans (eval-liftL (I r) x y) (inv r)) rel))
    ; safe = λ x inv → sound I P (Certificates.safe c) x inv
    }
