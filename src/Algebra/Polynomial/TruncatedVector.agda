{-# OPTIONS --safe --without-K #-}
-- The coefficient-vector model of A[X]/(Xⁿ).
--
-- `vec n p` lists the first n coefficients of p. It is the normal form of
-- the quotient `Algebra.Polynomial.TruncatedRing`:
--   p ≡ q mod Xⁿ  ⇔  vec n p ≡ vec n q              (`vec-agree`, `agree-vec`),
-- and it turns the ring operations into the vector operations of
-- agda-polynomial-algebra:
--   vec n (X·p)  ≡ T (vec n p)                       (`vec-X`),
--   vec n (Xᵏ·p) ≡ Tᵏ (vec n p)                      (`vec-Xpow`),
--   vec n (p·q)  ≡ low (vec n p) (vec n q)           (`vec-*`),
-- where T = push 0 is `Polynomial.Truncated.T` and `low` is the truncated
-- Cauchy product `Polynomial.Convolution.low`. Hence the range/kernel
-- description of Tᵏ in `Polynomial.Truncated` describes the ideals
-- (Xᵏ) of A[X]/(Xⁿ) (`multiple-low`: vec n (Xᵏ·p) has k leading zeros).
-- Proofs: vec (suc n) p = hd p ∷ vec n (tl p), so X·p ≈ 0 ∷ p becomes
-- push; convolution coefficients are polynomial product coefficients
-- (`convolution-coeff`, by induction on the first factor).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §9.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.TruncatedVector {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing as B using (Ring; Poly; coeff; hd; tl; coeff-tl; _≈ₚ_; at; _*ₚ_; _+ₚ_; _·_; X; coeff-+; coeff-·; shift-*; *-identityˡ)
open import Algebra.Polynomial.TruncatedRing isRing using (_≈[_]_; agree; Xpow; *-cong′)
import Algebra.Polynomial.TruncatedRing isRing as TR
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (_+_; _*_; 0#; 1#; zeroʳ; +-identityʳ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; toList)
open import Data.Vec.Properties using (tabulate∘lookup; tabulate-cong; lookup∘tabulate)
open import Data.Product.Base using (Σ; _,_)
import Data.List.Base as L
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Relation.Binary.PropositionalEquality as P
import Polynomial.Truncated (CommutativeRing.semiring Ring) as PT
open import Polynomial.Push using (push; iterate)
import Polynomial.Convolution Ring as C

------------------------------------------------------------------------
-- The first n coefficients

vec : (n : ℕ) → Poly → Vec A n
vec zero p = []
vec (suc n) p = hd p ∷ vec n (tl p)

lookup-vec : ∀ n p (i : Fin n) → lookup (vec n p) i ≡ coeff p (toℕ i)
lookup-vec (suc n) p F.zero = refl
lookup-vec (suc n) p (F.suc i) = trans (lookup-vec n (tl p) i) (coeff-tl p (toℕ i))

private
  vec-ext : ∀ {n} {u v : Vec A n} → (∀ i → lookup u i ≡ lookup v i) → u ≡ v
  vec-ext {u = u} {v} e = trans (sym (tabulate∘lookup u)) (trans (tabulate-cong e) (tabulate∘lookup v))

  Σ′ : ℕ → ℕ → Set
  Σ′ n i = Σ (Fin n) λ j → toℕ j ≡ i

  -- Every i < n is toℕ of some index.
  index : ∀ {n} i → i < n → Σ′ n i
  index {suc n} zero _ = F.zero , refl
  index {suc n} (suc i) (s≤s lt) = let (j , e) = index i lt in F.suc j , cong suc e

-- vec n is the normal form of equality modulo Xⁿ.
vec-agree : ∀ n {p q} → p ≈[ n ] q → vec n p ≡ vec n q
vec-agree n {p} {q} e = vec-ext λ i →
  trans (lookup-vec n p i) (trans (TR.low e (toℕ i) (toℕ<n i)) (sym (lookup-vec n q i)))

agree-vec : ∀ n {p q} → vec n p ≡ vec n q → p ≈[ n ] q
agree-vec n {p} {q} e = agree λ i lt → go (index i lt)
  where
  go : ∀ {i} → Σ′ n i → coeff p i ≡ coeff q i
  go (j , refl) = trans (sym (lookup-vec n p j)) (trans (cong (λ v → lookup v j) e) (lookup-vec n q j))

-- The vector, read back as a polynomial, agrees with p modulo Xⁿ.
toList-vec : ∀ n p → toList (vec n p) ≈[ n ] p
toList-vec n p = agree λ i lt → go n p i lt
  where
  go : ∀ n p i → i < n → coeff (toList (vec n p)) i ≡ coeff p i
  go (suc n) p zero _ = refl
  go (suc n) p (suc i) (s≤s lt) = trans (go n (tl p) i lt) (coeff-tl p i)

------------------------------------------------------------------------
-- Multiplication by X is T = push 0

private
  push-vec : ∀ n p → push (hd p) (vec n (tl p)) ≡ vec n p
  push-vec zero p = refl
  push-vec (suc n) p = cong (hd p ∷_) (push-vec n (tl p))

vec-shift : ∀ n p → vec n (0# L.∷ p) ≡ PT.T (vec n p)
vec-shift zero p = refl
vec-shift (suc n) p = cong (0# ∷_) (sym (push-vec n p))

vec-≈ : ∀ n {p q} → p ≈ₚ q → vec n p ≡ vec n q
vec-≈ n e = vec-agree n (TR.lift e)

vec-X : ∀ n p → vec n (X *ₚ p) ≡ PT.T (vec n p)
vec-X n p = trans (vec-≈ n (B.≈-trans (shift-* (1# L.∷ L.[]) p) (B.cons-cong refl (*-identityˡ p)))) (vec-shift n p)

vec-Xpow : ∀ n k p → vec n (Xpow k *ₚ p) ≡ iterate PT.T k (vec n p)
vec-Xpow n zero p = vec-≈ n (*-identityˡ p)
vec-Xpow n (suc k) p = trans (vec-≈ n (shift-* (Xpow k) p)) (trans (vec-shift n (Xpow k *ₚ p)) (cong PT.T (vec-Xpow n k p)))

-- Multiples of Xᵏ have k leading zero coefficients.
multiple-low : ∀ n k p → PT.Low k (vec n (Xpow k *ₚ p))
multiple-low n k p = P.subst (PT.Low k) (sym (vec-Xpow n k p)) (PT.range-low k (vec n p) (iterate PT.T k (vec n p)) (λ i → refl))

------------------------------------------------------------------------
-- Multiplication is the truncated Cauchy product

private
  head-coeff : ∀ {n} x (b : Vec A n) k → C.head-term x b k ≡ x * coeff (toList b) k
  head-coeff x [] k = sym (zeroʳ x)
  head-coeff x (y ∷ b) zero = refl
  head-coeff x (y ∷ b) (suc k) = head-coeff x b k

convolution-coeff : ∀ {m n} (a : Vec A m) (b : Vec A n) k → C.convolution a b k ≡ coeff (toList a *ₚ toList b) k
convolution-coeff [] b k = refl
convolution-coeff (x ∷ a) b zero = trans (C.convolution-zero x a b) (trans (head-coeff x b zero)
  (sym (trans (coeff-+ (x · toList b) _ zero) (trans (cong (_+ 0#) (coeff-· x (toList b) zero)) (+-identityʳ _)))))
convolution-coeff (x ∷ a) b (suc k) = trans (cong₂ _+_ (head-coeff x b (suc k)) (convolution-coeff a b k))
  (sym (trans (coeff-+ (x · toList b) _ (suc k)) (cong (_+ coeff (toList a *ₚ toList b) k) (coeff-· x (toList b) (suc k)))))

vec-* : ∀ n p q → vec n (p *ₚ q) ≡ C.low (vec n p) (vec n q)
vec-* n p q = vec-ext λ i → begin
  lookup (vec n (p *ₚ q)) i                                    ≡⟨ lookup-vec n (p *ₚ q) i ⟩
  coeff (p *ₚ q) (toℕ i)                                       ≡⟨ sym (TR.low (*-cong′ n (toList-vec n p) (toList-vec n q)) (toℕ i) (toℕ<n i)) ⟩
  coeff (toList (vec n p) *ₚ toList (vec n q)) (toℕ i)         ≡⟨ sym (convolution-coeff (vec n p) (vec n q) (toℕ i)) ⟩
  C.convolution (vec n p) (vec n q) (toℕ i)                    ≡⟨ sym (lookup∘tabulate (λ j → C.convolution (vec n p) (vec n q) (toℕ j)) i) ⟩
  lookup (C.low (vec n p) (vec n q)) i                         ∎
  where open P.≡-Reasoning
