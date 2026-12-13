{-# OPTIONS --safe --without-K #-}
-- A finite-field consequence certificate is a row combination of the
-- Macaulay matrix at its degree bound.
--
-- Take generators F₁, …, F_s and the field equations E₁, …, E_k
-- (Eⱼ = Xⱼ^q − Xⱼ). A `FiniteNullstellensatz.Certificate` with
--   G ≈ Σᵣ Aᵣ·Fᵣ + Σ b·x^α·Eⱼ
-- lists one row x^α·gen per term of each Aᵣ and per witness entry. If every
-- term lies in the box of individual degree ≤ D, these rows are a system
-- of `Certificate.Macaulay.Box k D` and the coefficient vector of G is a
-- row combination `rowComb g = coeffs G` (`box-solution`). The bound
--   D ≥ max (deg G, q − 1 + deg Fᵣ)   (`FiniteNullstellensatz.Bound`)
-- suffices. Then `MacaulayDecide.decide-consequence` on this Macaulay
-- matrix returns a combination, never a kernel refutation (`decide-left`):
-- every certificate within the box is found by linear algebra at degree D.
-- Scope: the matrix is the one built from the certificate's own rows. The
-- full Macaulay matrix with all shifts that fit in the box has more rows,
-- so the same combination solves it as well; enumerating those shifts is not done here.
-- Reference: F. S. Macaulay, The Algebraic Theory of Modular Systems,
--   Cambridge University Press, 1916; D. Lazard, Gröbner bases, Gaussian
--   elimination and resolution of systems of algebraic equations,
--   EUROCAL 1983.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Certificate.FiniteMacaulay {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _≤_)
import Data.Nat.Properties as ℕP
import Data.Fin.Base as F
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup; fromList)
open import Data.List.Base as List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁻)
import Data.List.Properties as ListP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Certificate.Macaulay isField using (Ring; Exp; SPoly; evalS; shift; scale; module System; module Box)
open import Certificate.FieldEquations isField using (coeffS; _≈_; module Field)
open Field q using (fieldEq; Witness; quotient)
open import Certificate.GridInterpolation isField inverse using (mulS; sumS)
open import Certificate.DegreeBounds isField inverse
  using (Deg; Within; within-++; within-mono; within-mulS; within-sumS; within-scale; within-shift)
open import Certificate.FiniteNullstellensatz isField inverse 1≢0
  using (Certificate; Bounded; Bound; combination)
import Certificate.MacaulayDecide isField inverse as MD
open CommutativeRing Ring renaming (_+_ to _⊞_) using (_⊞_)

----------------------------------------------------------------------
-- Generators F₁, …, F_s followed by the field equations E₁, …, E_k

module Rows {s k : ℕ} (F : Fin s → SPoly k) where

  gens : ∀ n → (Fin n → SPoly k) → Fin (n + k) → SPoly k
  gens zero F′ j = fieldEq j
  gens (suc n) F′ F.zero = F′ F.zero
  gens (suc n) F′ (F.suc i) = gens n (F′ ∘ F.suc) i

  gens-inl : ∀ n (F′ : Fin n → SPoly k) (r : Fin n) → gens n F′ (F.inject+ k r) ≡ F′ r
  gens-inl (suc n) F′ F.zero = refl
  gens-inl (suc n) F′ (F.suc r) = gens-inl n (F′ ∘ F.suc) r

  gens-inr : ∀ n (F′ : Fin n → SPoly k) (j : Fin k) → gens n F′ (F.raise n j) ≡ fieldEq j
  gens-inr zero F′ j = refl
  gens-inr (suc n) F′ j = gens-inr n (F′ ∘ F.suc) j

  gen : Fin (s + k) → SPoly k
  gen = gens s F

  -- One row x^α·gen i with coefficient c.
  Term : Set
  Term = Fin (s + k) × Exp k × Fin q

  expand : List Term → SPoly k
  expand [] = []
  expand ((i , α , c) ∷ L) = scale c (shift α (gen i)) ++ expand L

  rowsOf : Fin (s + k) → SPoly k → List Term
  rowsOf i [] = []
  rowsOf i ((c , α) ∷ p) = (i , α , c) ∷ rowsOf i p

  rowsF : ∀ n → (Fin n → Fin (s + k)) → (Fin n → SPoly k) → List Term
  rowsF zero inj A = []
  rowsF (suc n) inj A = rowsOf (inj F.zero) (A F.zero) ++ rowsF n (inj ∘ F.suc) (A ∘ F.suc)

  rowsW : Witness k → List Term
  rowsW [] = []
  rowsW ((b , α , j) ∷ W) = (F.raise s j , α , b) ∷ rowsW W

  -- Rows of the certificate: the terms of every Aᵣ, then the witness.
  certRows : (Fin s → SPoly k) → Witness k → List Term
  certRows A W = rowsF s (F.inject+ k) A ++ rowsW W

  expand-++ : ∀ L L′ → expand (L ++ L′) ≡ expand L ++ expand L′
  expand-++ [] L′ = refl
  expand-++ ((i , α , c) ∷ L) L′ = trans (cong (scale c (shift α (gen i)) ++_) (expand-++ L L′)) (sym (ListP.++-assoc (scale c (shift α (gen i))) (expand L) (expand L′)))

  expand-rowsOf : ∀ i p → expand (rowsOf i p) ≡ mulS p (gen i)
  expand-rowsOf i [] = refl
  expand-rowsOf i ((c , α) ∷ p) = cong (scale c (shift α (gen i)) ++_) (expand-rowsOf i p)

  expand-rowsF : ∀ n (inj : Fin n → Fin (s + k)) (A : Fin n → SPoly k) →
    expand (rowsF n inj A) ≡ sumS (λ r → mulS (A r) (gen (inj r)))
  expand-rowsF zero inj A = refl
  expand-rowsF (suc n) inj A = trans (expand-++ (rowsOf (inj F.zero) (A F.zero)) _)
    (cong₂ _++_ (expand-rowsOf (inj F.zero) (A F.zero)) (expand-rowsF n (inj ∘ F.suc) (A ∘ F.suc)))

  sumS-cong : ∀ {n} {f f′ : Fin n → SPoly k} → (∀ r → f r ≡ f′ r) → sumS f ≡ sumS f′
  sumS-cong {zero} e = refl
  sumS-cong {suc n} e = cong₂ _++_ (e F.zero) (sumS-cong (λ r → e (F.suc r)))

  expand-rowsW : ∀ W → expand (rowsW W) ≡ quotient W
  expand-rowsW [] = refl
  expand-rowsW ((b , α , j) ∷ W) = cong₂ (λ u v → scale b (shift α u) ++ v) (gens-inr s F j) (expand-rowsW W)

  -- The rows of a certificate expand to Σ Aᵣ·Fᵣ ++ quotient W.
  expand-certRows : ∀ A W → expand (certRows A W) ≡ sumS (λ r → mulS (A r) (F r)) ++ quotient W
  expand-certRows A W = trans (expand-++ (rowsF s (F.inject+ k) A) (rowsW W))
    (cong₂ _++_ (trans (expand-rowsF s (F.inject+ k) A) (sumS-cong (λ r → cong (mulS (A r)) (gens-inl s F r)))) (expand-rowsW W))

  ----------------------------------------------------------------------
  -- The row list as a system for `Certificate.Macaulay`

  entry : ∀ L → Fin (length L) → Term
  entry L ρ = lookup (fromList L) ρ

  whichL : ∀ L → Fin (length L) → Fin (s + k)
  whichL L ρ = proj₁ (entry L ρ)

  expL : ∀ L → Fin (length L) → Exp k
  expL L ρ = proj₁ (proj₂ (entry L ρ))

  coefL : ∀ L → Fin (length L) → Fin q
  coefL L ρ = proj₂ (proj₂ (entry L ρ))

  module SysL (L : List Term) = System gen (whichL L) (expL L)

  -- Σ g_ρ·x^(α_ρ)·gen(i_ρ) is the expansion of the row list.
  combine-expand : ∀ L → SysL.combine L (SysL.shifted L) (coefL L) ≡ expand L
  combine-expand [] = refl
  combine-expand ((i , α , c) ∷ L) = cong (scale c (shift α (gen i)) ++_) (combine-expand L)

  scale⁻ : ∀ {d : Deg k} g {p} → Within d (scale g p) → Within d p
  scale⁻ g {[]} [] = []
  scale⁻ g {_ ∷ _} (h ∷ hs) = h ∷ scale⁻ g hs

  -- Within a bound, every row lies within it.
  rows-within : ∀ (d : Deg k) L → Within d (expand L) → All (λ t → Within d (shift (proj₁ (proj₂ t)) (gen (proj₁ t)))) L
  rows-within d [] [] = []
  rows-within d ((i , α , c) ∷ L) h with ++⁻ (scale c (shift α (gen i))) h
  ... | hr , hrest = scale⁻ c hr ∷ rows-within d L hrest

----------------------------------------------------------------------
-- From a bounded certificate to a solution of the Macaulay system

module BoxSolution {s k : ℕ} (F : Fin s → SPoly k) (G : SPoly k) (D : ℕ) where
  open Rows F
  open Box k D using (Supported; inBox; col; coeffs; module Macaulay)

  within-supported : ∀ p → Within {k = k} (λ _ → D) p → Supported p
  within-supported [] [] = []
  within-supported ((c , γ) ∷ p) (h ∷ hp) = inBox γ h ∷ within-supported p hp

  coeffs≡coeffS : ∀ p j → coeffs p j ≡ coeffS p (col j)
  coeffs≡coeffS [] j = refl
  coeffs≡coeffS ((c , γ) ∷ p) j = cong (_⊞_ _) (coeffs≡coeffS p j)

  rows-supported : ∀ L → All (λ t → Within (λ _ → D) (shift (proj₁ (proj₂ t)) (gen (proj₁ t)))) L →
    ∀ ρ → Supported (SysL.shifted L ρ)
  rows-supported (x ∷ L) (px ∷ pxs) F.zero = within-supported _ px
  rows-supported (x ∷ L) (px ∷ pxs) (F.suc ρ) = rows-supported L pxs ρ

  module M L = Macaulay gen (whichL L) (expL L)

  -- If G ≈ expand L and expand L lies in the box, G is a row combination.
  solves : ∀ L → G ≈ expand L → ∀ j → M.rowComb L (coefL L) j ≡ coeffs G j
  solves L eq j = trans (sym (M.row-combination L (SysL.shifted L) (coefL L) j))
    (trans (cong (λ p → coeffs p j) (combine-expand L))
      (trans (coeffs≡coeffS (expand L) j) (trans (sym (_≈_.at eq (col j))) (sym (coeffs≡coeffS G j)))))

  record Solution (L : List Term) : Set where
    field
      supported : ∀ ρ → Supported (SysL.shifted L ρ)
      combination-of-rows : ∀ j → M.rowComb L (coefL L) j ≡ coeffs G j

  -- A row list that expands to G and lies in the box solves g·M = coeffs G.
  solution : ∀ L → G ≈ expand L → Within (λ _ → D) (expand L) → Solution L
  solution L eq w = record { supported = rows-supported L (rows-within _ L w) ; combination-of-rows = solves L eq }

  Left : ∀ {A B : Set} → A ⊎ B → Set
  Left (inj₁ _) = ⊤
  Left (inj₂ _) = ⊥

  -- The Macaulay decision returns a combination, never a refutation.
  decide-left : ∀ L → Solution L → Left (MD.decide-consequence (M.macaulay L) (coeffs G))
  decide-left L sol with MD.decide-consequence (M.macaulay L) (coeffs G) | MD.exclusive (M.macaulay L) (coeffs G) (coefL L)
  ... | inj₁ _ | _ = tt
  ... | inj₂ (y , kernel , sep) | ex = ex y (Solution.combination-of-rows sol) kernel sep

----------------------------------------------------------------------
-- Certificates within the box

module Complete {s k : ℕ} (F : Fin s → SPoly k) (G : SPoly k) (dF dG : Deg k) (D : ℕ)
  (hF : ∀ r → Within dF (F r)) (hG : Within dG G) (fits : ∀ i → Bound F G dF dG i ≤ D) where
  open Rows F
  open BoxSolution F G D

  -- The rows of a certificate within the bound solve the Macaulay system.
  box-solution : (c : Certificate F G) → Bounded F G (Bound F G dF dG) c → Solution (certRows (Certificate.coefficients c) (Certificate.witness c))
  box-solution c b = solution L eq (within-mono (λ i → fits i) (subst (Within (Bound F G dF dG)) (sym (expand-certRows A W)) bounded))
    where
    A = Certificate.coefficients c
    W = Certificate.witness c
    L = certRows A W
    eq : G ≈ expand L
    eq = subst (G ≈_) (sym (expand-certRows A W)) (Certificate.identity c)
    bounded = within-++
      (within-sumS (λ r → within-mono (λ i → ℕP.≤-trans (ℕP.≤-refl) (ℕP.m≤n⊔m (dG i) _)) (within-mulS (Bounded.coefficients-within b r) (hF r))))
      (Bounded.rows-within b)
