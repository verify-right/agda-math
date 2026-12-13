{-# OPTIONS --safe --without-K #-}
-- Polynomial invariants of polynomial transition systems over 𝔽_q.
--
-- The state space is 𝔽_qᵏ. A system is a polynomial update
-- x ↦ T(x) = (T₁(x), …, T_k(x)) with term lists Tⱼ (`Certificate.Macaulay`)
-- and an initial state x₀. A candidate invariant is a list of term lists
-- I₁, …, I_s (the invariant set is their common zeros) and a safety
-- property is a term list P (safe states: P(x) = 0). Verification checks
--   (init)     Iᵣ(x₀) = 0 for all r;
--   (preserve) Iᵣ(T(x)) = 0 whenever I(x) = 0;
--   (safe)     P(x) = 0 whenever I(x) = 0.
-- `verify` decides the three conditions by enumerating the grid (`points`)
-- and returns either a proof (`Verified`) or a concrete counterexample:
-- a failing initial constraint, a state in the invariant whose successor
-- leaves it, or an unsafe state in the invariant. A verified invariant
-- holds on every reachable state, which is therefore safe (`reachable-safe`).
-- The preservation condition is the consequence problem for Iᵣ∘T
-- (`substS`, `eval-substS`), so `Certificate.GridInterpolation` turns it
-- into algebraic certificates Iᵣ∘T = Σ aᵣᵢ Iᵢ on 𝔽_qᵏ.
-- Invariants of T₁ and T₂ are invariants of T₂∘T₁ (`compose`), and the
-- conjunction of two inductive invariants is inductive (`conjunction`).
-- This verifies a given invariant; it does not discover one.
-- Reference: Z. Manna and A. Pnueli, Temporal Verification of Reactive
--   Systems: Safety, Springer, 1995, Chapter 1 (invariance rule);
--   S. Sankaranarayanan, H. Sipma and Z. Manna, Non-linear loop invariant
--   generation using Gröbner bases, POPL 2004 (polynomial invariants).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Semantics.PolynomialInvariant {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_; all?; ¬∀⇒∃¬)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; tabulate)
open import Data.List.Base as List using (List; []; _∷_; _++_; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-concat⁺′; ∈-allFin)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (¬All⇒Any¬)
import Data.List.Relation.Unary.Any as Any
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_→?_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as P
open import Certificate.Macaulay isField using (Ring; Exp; mono; SPoly; evalS; scale; eval-scale; eval-++)
open import Certificate.GridInterpolation isField inverse using (mulS; eval-mulS; constS; eval-constS)
open CommutativeRing Ring using (_+_; _*_; 0#; 1#; zeroʳ; *-identityʳ)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)

------------------------------------------------------------------------
-- The grid as a list

points : ∀ k → List (Vec (Fin q) k)
points zero = [] ∷ []
points (suc k) = concatMap (λ a → List.map (a ∷_) (points k)) (List.allFin q)

points-complete : ∀ {k} (x : Vec (Fin q) k) → x ∈ points k
points-complete [] = Any.here refl
points-complete (a ∷ x) = ∈-concat⁺′ (∈-map⁺ (a ∷_) (points-complete x)) (∈-map⁺ (λ a → List.map (a ∷_) (points _)) (∈-allFin a))

-- ∀ x ∈ 𝔽_qᵏ, decided, with a counterexample on failure.
forall? : ∀ {k} {R : Vec (Fin q) k → Set} → (∀ x → Dec (R x)) → (∀ x → R x) ⊎ Σ (Vec (Fin q) k) (λ x → ¬ R x)
forall? {k} R? with All.all? R? (points k)
... | yes all = inj₁ (λ x → All.lookup all (points-complete x))
... | no ¬all = let w = ¬All⇒Any¬ R? (points k) ¬all in inj₂ (Any.lookup w , lookup-result w)
  where open import Data.List.Relation.Unary.Any.Properties using (lookup-result)

------------------------------------------------------------------------
-- Substitution of a polynomial map

powS : ∀ {k} → SPoly k → ℕ → SPoly k
powS p zero = constS 1#
powS p (suc e) = mulS p (powS p e)

eval-powS : ∀ {k} (p : SPoly k) e x → evalS (powS p e) x ≡ evalS p x ^ e
eval-powS p zero x = eval-constS 1# x
eval-powS p (suc e) x = trans (eval-mulS p (powS p e) x) (cong (_*_ (evalS p x)) (eval-powS p e x))

-- x^γ ∘ T = Πⱼ Tⱼ^γⱼ.
monoS : ∀ {k n} → Exp n → (Fin n → SPoly k) → SPoly k
monoS [] T = constS 1#
monoS (e ∷ es) T = mulS (powS (T F.zero) e) (monoS es (λ j → T (F.suc j)))

apply : ∀ {k n} → (Fin n → SPoly k) → Vec (Fin q) k → Vec (Fin q) n
apply T x = tabulate (λ j → evalS (T j) x)

eval-monoS : ∀ {k n} (γ : Exp n) (T : Fin n → SPoly k) x → evalS (monoS γ T) x ≡ mono γ (apply T x)
eval-monoS [] T x = eval-constS 1# x
eval-monoS (e ∷ es) T x = trans (eval-mulS (powS (T F.zero) e) _ x)
  (cong₂ _*_ (eval-powS (T F.zero) e x) (eval-monoS es (λ j → T (F.suc j)) x))

substS : ∀ {k n} → SPoly n → (Fin n → SPoly k) → SPoly k
substS [] T = []
substS ((c , γ) ∷ p) T = scale c (monoS γ T) ++ substS p T

eval-substS : ∀ {k n} (p : SPoly n) (T : Fin n → SPoly k) x → evalS (substS p T) x ≡ evalS p (apply T x)
eval-substS [] T x = refl
eval-substS ((c , γ) ∷ p) T x = trans (eval-++ (scale c (monoS γ T)) (substS p T) x)
  (cong₂ _+_ (trans (eval-scale c (monoS γ T) x) (cong (_*_ c) (eval-monoS γ T x))) (eval-substS p T x))

------------------------------------------------------------------------
-- Systems, verification and counterexamples

module System {k s} (T : Fin k → SPoly k) (x₀ : Vec (Fin q) k) (I : Fin s → SPoly k) (P : SPoly k) where

  step : Vec (Fin q) k → Vec (Fin q) k
  step = apply T

  Inv : Vec (Fin q) k → Set
  Inv x = ∀ r → evalS (I r) x ≡ 0#

  Safe : Vec (Fin q) k → Set
  Safe x = evalS P x ≡ 0#

  record Verified : Set where
    field
      init : Inv x₀
      preserve : ∀ x → Inv x → Inv (step x)
      safe : ∀ x → Inv x → Safe x

  data Counterexample : Set where
    bad-init : (r : Fin s) → evalS (I r) x₀ ≢ 0# → Counterexample
    escapes : (x : Vec (Fin q) k) → Inv x → ¬ Inv (step x) → Counterexample
    unsafe : (x : Vec (Fin q) k) → Inv x → ¬ Safe x → Counterexample

  private
    inv? : ∀ x → Dec (Inv x)
    inv? x = all? (λ r → evalS (I r) x ≟ 0#)

  verify : Verified ⊎ Counterexample
  verify with all? (λ r → evalS (I r) x₀ ≟ 0#)
  ... | no ¬init = let (r , nr) = ¬∀⇒∃¬ s (λ r → evalS (I r) x₀ ≡ 0#) (λ r → evalS (I r) x₀ ≟ 0#) ¬init in inj₂ (bad-init r nr)
  ... | yes init with forall? (λ x → inv? x →? inv? (step x))
  ...   | inj₂ (x , bad) = inj₂ (escapes x (keep x bad) (λ i′ → bad (λ _ → i′)))
    where
    keep : ∀ x → ¬ (Inv x → Inv (step x)) → Inv x
    keep x bad with inv? x
    ... | yes i = i
    ... | no ¬i = ⊥-elim (bad (λ i → ⊥-elim (¬i i)))
  ...   | inj₁ preserve with forall? (λ x → inv? x →? (evalS P x ≟ 0#))
  ...     | inj₁ safe = inj₁ (record { init = init ; preserve = preserve ; safe = safe })
  ...     | inj₂ (x , bad) = inj₂ (unsafe x (keep x bad) (λ s′ → bad (λ _ → s′)))
    where
    keep : ∀ x → ¬ (Inv x → Safe x) → Inv x
    keep x bad with inv? x
    ... | yes i = i
    ... | no ¬i = ⊥-elim (bad (λ i → ⊥-elim (¬i i)))

  run : ℕ → Vec (Fin q) k
  run zero = x₀
  run (suc n) = step (run n)

  reachable-inv : Verified → ∀ n → Inv (run n)
  reachable-inv v zero = Verified.init v
  reachable-inv v (suc n) = Verified.preserve v (run n) (reachable-inv v n)

  reachable-safe : Verified → ∀ n → Safe (run n)
  reachable-safe v n = Verified.safe v (run n) (reachable-inv v n)

  -- Iᵣ(T(x)) as a term list: preservation is the consequence problem
  -- "Iᵣ∘T vanishes on the common zeros of I".
  successor : Fin s → SPoly k
  successor r = substS (I r) T

  successor-eval : ∀ r x → evalS (successor r) x ≡ evalS (I r) (step x)
  successor-eval r x = eval-substS (I r) T x

------------------------------------------------------------------------
-- Composition

module _ {k} where
  Inductive : (Vec (Fin q) k → Vec (Fin q) k) → (Vec (Fin q) k → Set) → Set
  Inductive f R = ∀ x → R x → R (f x)

  compose : ∀ {f g R} → Inductive f R → Inductive g R → Inductive (λ x → g (f x)) R
  compose pf pg x r = pg _ (pf x r)

  conjunction : ∀ {f R S} → Inductive f R → Inductive f S → Inductive f (λ x → R x × S x)
  conjunction pr ps x (r , s) = pr x r , ps x s
