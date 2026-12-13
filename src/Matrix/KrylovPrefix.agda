{-# OPTIONS --safe --without-K #-}
-- Finite-prefix certification of recurrences for matrix-generated sequences.
--
-- Let s_k = u·Aᵏv over a finite field, A : n × n, and let q = (q₀, …, q_d)
-- be a candidate recurrence with residuals R_k = Σᵢ qᵢ s_{k+i}. Then
-- R_k = u·Aᵏw with w = q(A)v, so R is again matrix-generated. The minimal
-- annihilator of w (`Matrix.Krylov`) has degree L ≤ n and gives a monic
-- recurrence of length L for R. If R₀ = … = R_{n−1} = 0, induction on k
-- gives R_k = 0 for all k (`prefix-certificate`): checking n residuals
-- certifies the recurrence for the whole infinite sequence.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
--   University Press, 2013, Section 3.3 (Cayley–Hamilton and Krylov
--   dimension bound).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Matrix.KrylovPrefix {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {n : ℕ} (A : Fin n → Fin n → Fin q) (v : Fin n → Fin q)
  where

open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField using (Poly; Ring)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Row; dot)
import Matrix.Krylov isField inverse nontrivial A v as KV
import Matrix.KrylovSequence isField inverse nontrivial A v as SV
open KV using (apply; Ann; kry; dot-cong′)
open SV using (S; seq; W)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (0#; 1#; _+_; _*_; +-identityˡ; +-identityʳ; zeroʳ; *-identityˡ)
open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_; s≤s; z≤n; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Induction using (<-rec; <-Rec)
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)

------------------------------------------------------------------------
-- Scalar sequences with a monic recurrence

private
  S-snoc : ∀ (σ : ℕ → Fin q) r c t → S σ (r ++ c ∷ []) t ≡ S σ r t + c * σ (length r ℕ.+ t)
  S-snoc σ [] c t = trans (cong (c * σ t +_) refl) (trans (+-identityʳ _) (sym (+-identityˡ _)))
  S-snoc σ (e ∷ r) c t = trans (cong (λ w → e * σ t + w) (S-snoc σ r c (suc t)))
    (trans (sym (CommutativeRing.+-assoc Ring _ _ _)) (cong (λ w → (e * σ t + S σ r (suc t)) + c * σ w) (ℕP.+-suc (length r) t)))

  S-zero : ∀ (σ : ℕ → Fin q) r t → (∀ k → k < t ℕ.+ length r → σ k ≡ 0#) → S σ r t ≡ 0#
  S-zero σ [] t h = refl
  S-zero σ (c ∷ r) t h = trans (cong₂ _+_ (trans (cong (c *_) (h t (ℕP.≤-trans (s≤s (ℕP.m≤m+n t (length r))) (ℕP.≤-reflexive (sym (ℕP.+-suc t (length r))))))) (zeroʳ c))
    (S-zero σ r (suc t) (λ k lt → h k (subst (k <_) (sym (ℕP.+-suc t (length r))) lt)))) (+-identityˡ 0#)

-- If every window satisfies the monic recurrence r ++ [1] with |r| ≤ m and
-- the first m terms vanish, all terms vanish.
vanish-from-prefix : ∀ (σ : ℕ → Fin q) r m → length r ≤ m → (∀ t → S σ (r ++ 1# ∷ []) t ≡ 0#) → (∀ k → k < m → σ k ≡ 0#) → ∀ k → σ k ≡ 0#
vanish-from-prefix σ r m rm rec init = <-rec _ step
  where
  step : ∀ k → <-Rec (λ k → σ k ≡ 0#) k → σ k ≡ 0#
  step k ih with k ℕP.<? m
  ... | yes lt = init k lt
  ... | no ¬lt = trans (cong σ (sym k≡)) (trans (sym (*-identityˡ _)) (trans (sym (+-identityˡ _))
      (trans (cong (λ w → w + 1# * σ (ℓ ℕ.+ t)) (sym zeroS)) (trans (sym (S-snoc σ r 1# t)) (rec t)))))
    where
    ℓ = length r
    t = k ∸ ℓ
    ℓ≤k : ℓ ≤ k
    ℓ≤k = ℕP.≤-trans rm (ℕP.≮⇒≥ ¬lt)
    k≡ : ℓ ℕ.+ t ≡ k
    k≡ = ℕP.m+[n∸m]≡n ℓ≤k
    zeroS : S σ r t ≡ 0#
    zeroS = S-zero σ r t (λ j lt → ih (subst (_ <_) (trans (ℕP.+-comm t ℓ) k≡) lt))

------------------------------------------------------------------------
-- The residual sequence of a candidate recurrence

module Certificate (u : Row n) (ql : List (Fin q)) where
  w : Row n
  w = apply ql v

  import Matrix.Krylov isField inverse nontrivial A w as KW
  import Matrix.KrylovSequence isField inverse nontrivial A w as SW
  module P = KW.Properties KW.krylov

  -- Σᵢ qᵢ A^(k+i) v = Aᵏ(q(A)v).
  W-kry : ∀ k r → W ql k r ≡ KW.kry k r
  W-kry zero r = sym (SV.W0′ ql r)
  W-kry (suc k) r = trans (SV.W-shift′ ql k r) (dot-cong′ (A r) (W-kry k))

  residual-matrix-generated : ∀ k → S (seq u) ql k ≡ SW.seq u k
  residual-matrix-generated k = trans (sym (SV.S-dot′ u ql k)) (dot-cong′ u (W-kry k))

  -- The residual sequence satisfies the monic recurrence of the minimal
  -- annihilator of w = q(A)v.
  residual-recurrence : ∀ t → S (SW.seq u) P.p-list t ≡ 0#
  residual-recurrence t = trans (sym (SW.S-dot′ u P.p-list t))
    (trans (dot-cong′ u (SW.W-zero′ P.p-list P.p-list-annihilates t)) (KV.dotR0 u))

  -- If the first n residuals vanish, all residuals vanish.
  prefix-certificate : (∀ k → k < n → S (seq u) ql k ≡ 0#) → ∀ k → S (seq u) ql k ≡ 0#
  prefix-certificate h k = trans (residual-matrix-generated k)
    (vanish-from-prefix (SW.seq u) (Data.List.Base.tabulate (KW.Annihilator.coefficients KW.krylov)) n len≤n residual-recurrence
      (λ j lt → trans (sym (residual-matrix-generated j)) (h j lt)) k)
    where
    len≤n : length (Data.List.Base.tabulate (KW.Annihilator.coefficients KW.krylov)) ≤ n
    len≤n = subst (_≤ n) (sym (KW.length-tab′ (KW.Annihilator.coefficients KW.krylov))) (KW.Annihilator.L≤n KW.krylov)
