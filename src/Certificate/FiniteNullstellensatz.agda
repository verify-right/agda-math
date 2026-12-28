{-# OPTIONS --safe --without-K #-}
-- Polynomial consequence certificates over a finite field, at the level of
-- coefficients.
--
-- Over 𝔽_q (carrier Fin q, with x^q = x for every x), for term lists
-- F₁, …, F_s and G in k variables, exactly one of the following is
-- returned (`decide`):
--   * a point x ∈ 𝔽_qᵏ with Fᵣ(x) = 0 for all r and G(x) ≠ 0;
--   * term lists A₁, …, A_s and a quotient witness W with
--       G ≈ Σᵣ Aᵣ·Fᵣ + Σ_{(b,α,j)∈W} b·x^α·(Xⱼ^q − Xⱼ)
--     as polynomials (equal coefficients, `FieldEquations._≈_`).
-- Proof of the second case. The coefficients Aᵣ interpolate the pointwise
-- certificate of `GridInterpolation.Grid.Consequence`, so
-- H = G − Σ Aᵣ·Fᵣ vanishes on 𝔽_qᵏ. Reduction by the field equations
-- (`FieldEquations.Field.Reduction.reduce`) writes H ≃ R + quotient W
-- with R reduced. The field equations vanish on 𝔽_qᵏ, so R vanishes there
-- too, and R has zero coefficients (`ReducedUniqueness.vanishing⇒zero`).
-- Hence H ≈ quotient W, which is the identity above.
-- Each Aᵣ·Fᵣ is a list of shifted, scaled copies of Fᵣ (`mulS`), i.e. a
-- row combination of a Macaulay matrix (`Certificate.Macaulay`).
-- The reduction uses x^q = x, proved in `LinearAlgebra.FiniteFieldFrobenius` (agda-linear-algebra).
-- The construction enumerates all qᵏ points; it shows completeness, not
-- an efficient certificate search.
-- Reference: N. Alon, Combinatorial Nullstellensatz, Combin. Probab.
--   Comput. 8 (1999), Theorem 1.1 and its finite-field corollaries;
--   R. Lidl and H. Niederreiter, Finite Fields, Chapter 6, §1.
-- Related: OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/EffectiveNull/Certificate.lean
--   (bounded certificates; the completeness statement there is not ported).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Bundles using (CommutativeRing)
import Data.List.Base
module Certificate.FiniteNullstellensatz {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import LinearAlgebra.FiniteFieldFrobenius isField inverse 1≢0 using (frobenius)
open import Data.Nat.Base as ℕ using (zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
import Data.Fin.Base as F
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as P
open import Certificate.Macaulay isField using (Ring; Exp; mono; SPoly; evalS; scale; eval-scale; eval-++)
open import Certificate.FieldEquations isField using (coeffS; _≈_; coeffs; at; coeff-++; coeff-scale; module Field)
open import Certificate.GridInterpolation isField inverse using (mulS; eval-mulS; sumS; eval-sumS; module Grid)
open import Certificate.DegreeBounds isField inverse using (Deg; Within; within-++; within-scale; within-sumS; within-mono; within-mulS; interpolate-within)
open import Certificate.ReducedUniqueness isField inverse 1≢0 using (vanishing⇒zero)
open Field q using (fieldEq; Witness; quotient; quotient-zero; _≃_; module Reduction)
open CommutativeRing Ring using (_+_; _*_; -_; 0#; 1#; *-identityˡ; zeroʳ; +-identityʳ)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open P.≡-Reasoning

private
  power : ∀ n x → Data.List.Base.foldr _⊗_ 𝟙 (Data.List.Base.replicate n x) ≡ x ^ n
  power zero x = refl
  power (suc n) x = cong (x *_) (power n x)

  frobenius′ : ∀ x → x ^ q ≡ x
  frobenius′ x = trans (sym (power q x)) (frobenius x)

  -- q ≥ 2 because 0 ≠ 1 in Fin q.
  two≤q : 2 ≤ q
  two≤q = go q 𝟘 𝟙 1≢0
    where
    go : ∀ n (a b : Fin n) → b ≢ a → 2 ≤ n
    go (suc zero) F.zero F.zero ne = ⊥-elim (ne refl)
    go (suc (suc n)) a b ne = s≤s (s≤s z≤n)

  -- Xⱼ^q − Xⱼ vanishes at every point of 𝔽_qᵏ.
  field-zero : ∀ {k} (x : Vec (Fin q) k) j → evalS (fieldEq j) x ≡ 0#
  field-zero x j = trans (cong₂ (λ u v → 1# * u + (- 1# * v + 0#)) (mono-single q) (mono-single 1))
    (trans (cong (λ u → 1# * u + (- 1# * lookup x j ^ 1 + 0#)) (frobenius′ (lookup x j)))
      (solve 1 (λ y → con (+ 1) :* y :+ ((:- con (+ 1)) :* (y :* con (+ 1)) :+ con (+ 0)) := con (+ 0)) refl (lookup x j)))
    where
    mono-single : ∀ m → mono (Field.single q j m) x ≡ lookup x j ^ m
    mono-single m = go j x
      where
      ones : ∀ {n} (y : Vec (Fin q) n) → mono (Vec.replicate n 0) y ≡ 1#
      ones [] = refl
      ones (y ∷ ys) = trans (cong (1# *_) (ones ys)) (*-identityˡ 1#)
      go : ∀ {n} (i : Fin n) (y : Vec (Fin q) n) → mono (Field.single q i m) y ≡ lookup y i ^ m
      go F.zero (y ∷ ys) = trans (cong (y ^ m *_) (ones ys)) (CommutativeRing.*-identityʳ Ring _)
      go (F.suc i) (y ∷ ys) = trans (*-identityˡ _) (go i ys)

-- A point where every Fᵣ vanishes and G does not.
Counterexample′ : ∀ {k s} (F : Fin s → SPoly k) (G : SPoly k) → Vec (Fin q) k → Set
Counterexample′ {k} F G = Grid.Consequence.Counterexample k F G

module _ {k s} (F : Fin s → SPoly k) (G : SPoly k) where
  open Grid k using (module Consequence)
  open Consequence F G using (Counterexample; coefficient; decide-consequence; coefficient-interpolates)

  -- Σᵣ Aᵣ·Fᵣ.
  combination : (Fin s → SPoly k) → SPoly k
  combination A = sumS (λ r → mulS (A r) (F r))

  record Certificate : Set where
    field
      coefficients : Fin s → SPoly k
      witness : Witness k
      identity : G ≈ (combination coefficients ++ quotient witness)
      values : ∀ x → evalS G x ≡ sum (λ r → evalS (coefficients r) x * evalS (F r) x)
      -- Degree control: the quotient rows stay within any bound d that
      -- contains G and every product Aᵣ·Fᵣ.
      witness-within : ∀ d → Within d G → (∀ r → Within d (mulS (coefficients r) (F r))) → Within d (quotient witness)

  -- From a pointwise certificate to a polynomial identity.
  lift-certificate : (A : Fin s → SPoly k) →
    (∀ x → sum (λ r → evalS (A r) x * evalS (F r) x) ≡ evalS G x) → Certificate
  lift-certificate A pointwise = record { coefficients = A ; witness = W ; identity = coeffs identity′ ; values = λ x → sym (pointwise x)
    ; witness-within = λ d hG hC → Result.rows-within R d (within-++ hG (within-scale (- 1#) (within-sumS hC))) }
    where
    C = combination A
    H = G ++ scale (- 1#) C
    open Reduction two≤q using (reduce; module Result)
    R = reduce H
    red = Result.reduced R
    W = Result.witness R
    equiv : H ≃ (red ++ quotient W)
    equiv = Result.equiv R

    eval-C : ∀ x → evalS C x ≡ evalS G x
    eval-C x = trans (eval-sumS (λ r → mulS (A r) (F r)) x)
      (trans (sum-cong-≋ {s} (λ r → eval-mulS (A r) (F r) x)) (pointwise x))

    red-zero : ∀ x → evalS red x ≡ 0#
    red-zero x = begin
      evalS red x                                   ≡⟨ solve 2 (λ r w → r := (r :+ w) :+ (:- w)) refl (evalS red x) (evalS (quotient W) x) ⟩
      (evalS red x + evalS (quotient W) x) + - evalS (quotient W) x
        ≡⟨ cong₂ (λ u v → u + - v) (sym (eval-++ red (quotient W) x)) (quotient-zero W x (field-zero x)) ⟩
      evalS (red ++ quotient W) x + - 0#            ≡⟨ cong (λ u → u + - 0#) (sym (proj₂ equiv x)) ⟩
      evalS H x + - 0#                              ≡⟨ cong (λ u → u + - 0#) (trans (eval-++ G (scale (- 1#) C) x) (cong (_+_ (evalS G x)) (eval-scale (- 1#) C x))) ⟩
      evalS G x + - 1# * evalS C x + - 0#           ≡⟨ cong (λ u → evalS G x + - 1# * u + - 0#) (eval-C x) ⟩
      evalS G x + - 1# * evalS G x + - 0#           ≡⟨ solve 1 (λ g → g :+ (:- con (+ 1)) :* g :+ (:- con (+ 0)) := con (+ 0)) refl (evalS G x) ⟩
      0#                                            ∎

    identity′ : ∀ γ → coeffS G γ ≡ coeffS (C ++ quotient W) γ
    identity′ γ = begin
      coeffS G γ
        ≡⟨ solve 2 (λ g c → g := (g :+ (:- con (+ 1)) :* c) :+ (c :+ con (+ 0))) refl (coeffS G γ) (coeffS C γ) ⟩
      (coeffS G γ + - 1# * coeffS C γ) + (coeffS C γ + 0#)
        ≡⟨ cong (λ u → u + (coeffS C γ + 0#)) (sym (trans (coeff-++ G (scale (- 1#) C) γ) (cong (_+_ (coeffS G γ)) (coeff-scale (- 1#) C γ)))) ⟩
      coeffS H γ + (coeffS C γ + 0#)
        ≡⟨ cong (λ u → u + (coeffS C γ + 0#)) (trans (at (proj₁ equiv) γ) (trans (coeff-++ red (quotient W) γ) (cong (_+ coeffS (quotient W) γ) (vanishing⇒zero red (Result.is-reduced R) red-zero γ)))) ⟩
      (0# + coeffS (quotient W) γ) + (coeffS C γ + 0#)
        ≡⟨ solve 2 (λ w c → (con (+ 0) :+ w) :+ (c :+ con (+ 0)) := c :+ w) refl (coeffS (quotient W) γ) (coeffS C γ) ⟩
      coeffS C γ + coeffS (quotient W) γ
        ≡⟨ sym (coeff-++ C (quotient W) γ) ⟩
      coeffS (C ++ quotient W) γ ∎

  -- A certificate forces G to vanish at every common zero of the Fᵣ.
  sound : (c : Certificate) → ∀ x → (∀ r → evalS (F r) x ≡ 0#) → evalS G x ≡ 0#
  sound c x z = trans (Certificate.values c x)
    (trans (sum-cong-≋ {s} (λ r → trans (cong (evalS (Certificate.coefficients c r) x *_) (z r)) (zeroʳ _))) (zeros s))
    where open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using () renaming (sum-replicate-zero to zeros)

  -- Counterexample, or a coefficient-level certificate.
  decide : Σ (Vec (Fin q) k) Counterexample ⊎ Certificate
  decide = map-right (decide-consequence)
    where
    map-right : Σ (Vec (Fin q) k) Counterexample ⊎ (∀ x → sum (λ r → evalS (coefficient r) x * evalS (F r) x) ≡ evalS G x) →
      Σ (Vec (Fin q) k) Counterexample ⊎ Certificate
    map-right (inj₁ c) = inj₁ c
    map-right (inj₂ p) = inj₂ (lift-certificate coefficient p)

  -- Degree bounds. If every Fᵣ is within dF and G is within dG, `decide`
  -- yields coefficients of individual degree ≤ q − 1 and quotient rows
  -- x^α·(Xⱼ^q − Xⱼ) within D i = max (dG i) (q − 1 + dF i), the bound of
  -- the Macaulay box that contains the whole certificate.
  Bound : Deg k → Deg k → Deg k
  Bound dF dG i = dG i ℕ.⊔ ((q ℕ.∸ 1) ℕ.+ dF i)

  record Bounded (D : Deg k) (c : Certificate) : Set where
    field
      coefficients-within : ∀ r → Within (λ _ → q ℕ.∸ 1) (Certificate.coefficients c r)
      rows-within : Within D (quotient (Certificate.witness c))

  decide-bounded : ∀ (dF dG : Deg k) → (∀ r → Within dF (F r)) → Within dG G →
    Σ (Vec (Fin q) k) Counterexample ⊎ Σ Certificate (Bounded (Bound dF dG))
  decide-bounded dF dG hF hG with decide-consequence
  ... | inj₁ c = inj₁ c
  ... | inj₂ p = inj₂ (cert , record { coefficients-within = coeff-within ; rows-within = rows })
    where
    cert = lift-certificate coefficient p
    coeff-within : ∀ r → Within (λ _ → q ℕ.∸ 1) (coefficient r)
    coeff-within r = subst (Within (λ _ → q ℕ.∸ 1)) (sym (proj₂ (coefficient-interpolates r))) (interpolate-within k {proj₁ (coefficient-interpolates r)})
    prod : ∀ r → Within (Bound dF dG) (mulS (coefficient r) (F r))
    prod r = within-mono (λ i → ℕP.≤-trans (ℕP.≤-refl) (ℕP.m≤n⊔m (dG i) _)) (within-mulS (coeff-within r) (hF r))
    rows = Certificate.witness-within cert (Bound dF dG) (within-mono (λ i → ℕP.m≤m⊔n (dG i) _) hG) prod
