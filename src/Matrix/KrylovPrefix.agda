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
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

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

------------------------------------------------------------------------
-- Synthesis from the first 2n terms

module Extrapolation (u : Row n) where
  open import Algebra.Polynomial.Base isField using (coeff; _*ₚ_; _≈ₚ_; coeffs; at; *-congˡ)
  open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse nontrivial using (Below; below-length)
  open import Algebra.Polynomial.LinearRecurrence isField _≟_ inverse nontrivial using (Connection; gap)
  open import Algebra.Polynomial.RecurrenceSynthesis isField _≟_ inverse nontrivial using (from-gap; synthesize; Synthesis)
  open import Data.List.Base using (reverse; tabulate)
  open import Data.List.Properties using (reverse-involutive; length-reverse; length-tabulate)
  open import Data.Fin.Base using (toℕ)

  N : ℕ
  N = n ℕ.+ n

  -- The first 2n terms.
  a : Poly
  a = tabulate {n = N} (λ i → seq u (toℕ i))

  a-coeff : ∀ k → k < N → coeff a k ≡ seq u k
  a-coeff k lt = trans (KV.coeff-tab-lt′ (λ i → seq u (toℕ i)) k lt) (cong (seq u) (KV.toℕ-fromℕ<″ lt))

  -- The list (c_d, …, c₀) of a polynomial c of length d.
  Q : ℕ → Poly → List (Fin q)
  Q d c = reverse (tabulate {n = suc d} (λ i → coeff c (toℕ i)))

  len-Q : ∀ d c → length (Q d c) ≡ suc d
  len-Q d c = trans (length-reverse (tabulate {n = suc d} (λ i → coeff c (toℕ i)))) (length-tabulate (λ i → coeff c (toℕ i)))

  -- Coefficient d + t of c·a is the residual at t.
  residual-coeff : ∀ d c → Below c (suc d) → ∀ t → t ℕ.+ suc d ≤ N → coeff (c *ₚ a) (d ℕ.+ t) ≡ S (seq u) (Q d c) t
  residual-coeff d c B t fit = trans (at (*-congˡ a (KV.tab-coeffs′ B)) (d ℕ.+ t))
    (trans (cong (λ l → coeff (l *ₚ a) (d ℕ.+ t)) (sym (reverse-involutive (tabulate {n = suc d} (λ i → coeff c (toℕ i))))))
      (trans (SV.conv-at′ a (Q d c) d t (len-Q d c)) (SV.S-cong′ a N u a-coeff (Q d c) t (subst (λ m → t ℕ.+ m ≤ N) (sym (len-Q d c)) fit))))

  -- A connection polynomial for the first 2n terms, of length d ≤ n, is
  -- valid for the whole sequence.
  extrapolate : ∀ {d c} → d ≤ n → Connection d N a c → ∀ t → S (seq u) (Q d c) t ≡ 0#
  extrapolate {d} {c} dn C = Certificate.prefix-certificate u (Q d c) λ t lt →
    trans (sym (residual-coeff d c (Connection.c-small C) t (fit t lt)))
      (gap C (d ℕ.+ t) (ℕP.m≤m+n d t) (ℕP.+-mono-≤-< dn lt))
    where
    fit : ∀ t → t < n → t ℕ.+ suc d ≤ N
    fit t lt = subst (_≤ N) (sym (ℕP.+-suc t d)) (ℕP.+-mono-≤ lt dn)

  -- Conversely, a recurrence valid for the whole sequence is a connection
  -- polynomial for the first 2n terms.
  restrict : ∀ {d c} → d ≤ N → coeff c 0 ≡ 1# → (B : Below c (suc d)) → (∀ t → S (seq u) (Q d c) t ≡ 0#) → Connection d N a c
  restrict {d} {c} dN c₀ B valid = from-gap c a dN c₀ B λ m dm mN →
    subst (λ k → coeff (c *ₚ a) k ≡ 0#) (ℕP.m+[n∸m]≡n dm)
      (trans (residual-coeff d c B (m ∸ d) (subst (_≤ N) (sym (trans (ℕP.+-suc (m ∸ d) d) (cong suc (ℕP.m∸n+n≡m dm)))) mN)) (valid (m ∸ d)))

  -- The reference solver applied to the first 2n terms returns a shortest
  -- recurrence of the infinite sequence.
  record Extrapolated : Set where
    field
      len : ℕ
      len≤n : len ≤ n
      connection : Poly
      correct : Connection len N a connection
      -- The recurrence holds for every k, not only on the first 2n terms.
      valid-forever : ∀ t → S (seq u) (Q len connection) t ≡ 0#
      -- No shorter recurrence is valid for the infinite sequence.
      minimal-forever : ∀ d c → d < len → coeff c 0 ≡ 1# → Below c (suc d) → (∀ t → S (seq u) (Q d c) t ≡ 0#) → ⊥

  extrapolated : Extrapolated
  extrapolated = record
    { len = ℓ ; len≤n = ℓ≤n ; connection = Synthesis.connection S2 ; correct = Synthesis.correct S2
    ; valid-forever = extrapolate ℓ≤n (Synthesis.correct S2)
    ; minimal-forever = λ d c lt c₀ B valid →
        Synthesis.minimal S2 d lt c (restrict (ℕP.≤-trans (ℕP.<⇒≤ lt) (ℕP.≤-trans ℓ≤n (ℕP.m≤m+n n n))) c₀ B valid)
    }
    where
    S2 = synthesize a N
    ℓ = Synthesis.length S2
    module R = SV.Recurrence KV.krylov u N
    L = KV.Annihilator.L KV.krylov
    ℓ≤n : ℓ ≤ n
    ℓ≤n with ℕP.<-cmp L ℓ
    ... | tri< lt _ _ = ⊥-elim (Synthesis.minimal S2 L lt R.reversed (R.reversed-connection (ℕP.≤-trans (KV.Annihilator.L≤n KV.krylov) (ℕP.m≤m+n n n))))
    ... | tri≈ _ eq _ = ℕP.≤-trans (ℕP.≤-reflexive (sym eq)) (KV.Annihilator.L≤n KV.krylov)
    ... | tri> _ _ gt = ℕP.≤-trans (ℕP.<⇒≤ gt) (KV.Annihilator.L≤n KV.krylov)
