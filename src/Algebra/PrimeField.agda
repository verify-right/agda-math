{-# OPTIONS --safe --without-K #-}
-- The elements fixed by Frobenius form the prime field.
--
-- A is an integral domain with decidable equality and characteristic p
-- (p prime, p·1 = 0, and the multiples 0·1, …, (p−1)·1 distinct). Each
-- n·1 is a root of Y^p − Y (Fermat, `Algebra.Frobenius.fermat`); a
-- polynomial of degree p has at most p roots (`Algebra.Polynomial.Roots.
-- roots-bound`). Hence a root x of Y^p − Y, i.e. x^p = x, equals some n·1
-- with n < p (`fixed⇒prime`): otherwise Y^p − Y would have p + 1 roots.
-- With `Algebra.Polynomial.Conjugates.fixed-coefficients`, the polynomial
-- of a Frobenius orbit has coefficients in the prime field.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter V, §5 (the prime field is the fixed field of Frobenius).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Primality using (Prime)
module Algebra.PrimeField {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (1≢0 : 𝟙 ≢ 𝟘)
  (integral : ∀ {a b} → a ≢ 𝟘 → b ≢ 𝟘 → a ⊗ b ≢ 𝟘)
  {p : ℕ} (prime : Prime p)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (Σ; ∃; _,_) renaming (_×_ to _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong)

open import Algebra.Polynomial.Base isRing
R = Ring
open CommutativeRing R using (zeroʳ; +-identityʳ)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring R) using (_×_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring R) using (_^_)
open import Algebra.Polynomial.Degree isRing _≟_ hiding (module Domain)
open import Algebra.Polynomial.Roots isRing _≟_ using (lin; pow; module Domain)
open Domain 1≢0 integral using (roots-bound; pow-degree; lin-degree)
import Ring.IntegerSolver R as S
open import Data.Integer.Base using (+_)

module _ (char : p × 1# ≡ 0#)
  (distinct : ∀ m n → m < p → n < p → m × 1# ≡ n × 1# → m ≡ n) where

  open import Algebra.Frobenius R using (module Characteristic)
  open Characteristic prime char using (fermat)

  -- Y^p − Y.
  F : Poly
  F = pow (lin 0#) p +ₚ (-ₚ lin 0#)

  private
    eval-lin0 : ∀ x → eval (lin 0#) x ≡ x
    eval-lin0 x = S.solve 1 (λ x → (S.:- S.con (+ 0)) S.:+ x S.:* (S.con (+ 1) S.:+ x S.:* S.con (+ 0)) S.:= x) refl x

    eval-pow : ∀ m x → eval (pow (lin 0#) m) x ≡ x ^ m
    eval-pow zero x = eval-const 1# x
    eval-pow (suc m) x = trans (eval-* (lin 0#) (pow (lin 0#) m) x) (P.cong₂ _*_ (eval-lin0 x) (eval-pow m x))

  eval-F : ∀ x → eval F x ≡ x ^ p + (- x)
  eval-F x = trans (eval-+ (pow (lin 0#) p) (-ₚ lin 0#) x) (P.cong₂ _+_ (eval-pow p x) (trans (eval-neg (lin 0#) x) (cong -_ (eval-lin0 x))))

  private
    2≤p : 1 < p
    2≤p = Data.Nat.Base.nonTrivial⇒n>1 p {{Data.Nat.Primality.prime⇒nonTrivial prime}}
      where import Data.Nat.Primality; import Data.Nat.Base

  F-degree : Degree F p
  F-degree = degree-at lead high
    where
    P = pow-degree 0# p
    low : ∀ n → 1 < n → coeff (-ₚ lin 0#) n ≡ 0#
    low (suc zero) (s≤s ())
    low (suc (suc n)) _ = refl
    lead : coeff F p ≢ 0#
    lead z = leading P (trans (sym (trans (coeff-+ (pow (lin 0#) p) (-ₚ lin 0#) p) (trans (cong (λ v → coeff (pow (lin 0#) p) p + v) (low p 2≤p)) (+-identityʳ _)))) z)
    high : ∀ n → p < n → coeff F n ≡ 0#
    high n lt = trans (coeff-+ (pow (lin 0#) p) (-ₚ lin 0#) n)
      (trans (P.cong₂ _+_ (above P n lt) (low n (ℕP.<-trans 2≤p lt))) (+-identityʳ 0#))

  -- The elements (k−1)·1, …, 1·1, 0·1.
  elems : ℕ → List A
  elems zero = []
  elems (suc k) = (k × 1#) ∷ elems k

  private
    -- Members of elems k are j·1 with j < k.
    small : ∀ k → All (λ a → ∃ λ j → j < k ∧ a ≡ j × 1#) (elems k)
    small zero = []
    small (suc k) = (k , ℕP.n<1+n k , refl) ∷ All.map (λ (j , j<k , e) → j , ℕP.m<n⇒m<1+n j<k , e) (small k)

    distinct-elems : ∀ k → k ≤ p → AllPairs _≢_ (elems k)
    distinct-elems zero _ = []
    distinct-elems (suc k) k<p = All.map (λ { (j , j<k , refl) e → ℕP.<-irrefl refl (P.subst (_< k) (sym (distinct k j k<p (ℕP.<-trans j<k k<p) e)) j<k) }) (small k)
      ∷ distinct-elems k (ℕP.<⇒≤ k<p)

    root-elems : ∀ k → All (λ a → eval F a ≡ 0#) (elems k)
    root-elems zero = []
    root-elems (suc k) = trans (eval-F (k × 1#)) (trans (cong (λ v → v + (- (k × 1#))) (fermat k)) (CommutativeRing.-‿inverseʳ R _)) ∷ root-elems k

    length-elems : ∀ k → length (elems k) ≡ k
    length-elems zero = refl
    length-elems (suc k) = cong suc (length-elems k)

  -- x^p = x forces x = n·1 for some n < p.
  fixed⇒prime : ∀ x → x ^ p ≡ x → ∃ λ n → n < p ∧ x ≡ n × 1#
  fixed⇒prime x fix = search p ℕP.≤-refl λ j p≤j j<p → ⊥-elim (ℕP.<-irrefl refl (ℕP.<-≤-trans j<p p≤j))
    where
    -- Search k − 1, …, 0; `none` records the indices already excluded.
    search : ∀ k → k ≤ p → (∀ j → k ≤ j → j < p → x ≢ j × 1#) → ∃ λ n → n < p ∧ x ≡ n × 1#
    search (suc k) k<p none with x ≟ (k × 1#)
    ... | yes e = k , k<p , e
    ... | no ne = search k (ℕP.<⇒≤ k<p) λ j k≤j j<p → case k≤j j<p
      where
      case : ∀ {j} → k ≤ j → j < p → x ≢ j × 1#
      case {j} k≤j j<p with ℕP.m≤n⇒m<n∨m≡n k≤j
      ... | inj₁ k<j = none j k<j j<p
      ... | inj₂ refl = ne
    search zero _ none = ⊥-elim (ℕP.<-irrefl refl (P.subst (λ l → suc l ≤ p) (length-elems p)
        (roots-bound (x ∷ elems p) F-degree (outside ∷ distinct-elems p ℕP.≤-refl) (x-root ∷ root-elems p))))
      where
      x-root : eval F x ≡ 0#
      x-root = trans (eval-F x) (trans (cong (λ v → v + (- x)) fix) (CommutativeRing.-‿inverseʳ R x))
      outside : All (x ≢_) (elems p)
      outside = All.map (λ { (j , j<p , refl) e → none j z≤n j<p e }) (small p)
