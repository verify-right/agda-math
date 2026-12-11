{-# OPTIONS --safe --without-K #-}
-- Exact rational sum-of-squares certificates for univariate polynomials.
--
-- A certificate for P(r) = Σ_{j ≤ 2k} c_j r^j is a list of pairs (wᵢ, sᵢ)
-- with wᵢ ∈ ℚ and sᵢ of degree ≤ k. `certifies?` decides
--   (a) Σᵢ wᵢ sᵢ² = P coefficientwise (an exact identity in ℚ[r]) and
--   (b) every wᵢ ≥ 0.
-- `nonneg`: a checked certificate gives P(r) ≥ 0 for every r ∈ ℚ, because
-- evaluation is a ring homomorphism (`Polynomial.DenseLaws`) and
-- w·s(r)² ≥ 0. The certificate is untrusted (e.g. from an LDL or
-- semidefinite factorization); only the check is trusted.
-- Shifted forms P ≥ m follow by certifying P − m.
-- Reference: Parrilo, "Semidefinite programming relaxations for
-- semialgebraic problems", Math. Program. 96 (2003) — SOS certificates;
-- the exact rational check is the standard verification step.
module Rational.SOS where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _*_; _+_)
import Data.Rational.Properties as ℚP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Vec.Base using (Vec)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality
open import Polynomial.DenseLaws ℚP.+-*-commutativeRing using (Poly; eval; zeroP; addP; scale; mulP; toVec;
  zero-eval; add-eval; scale-eval; mul-eval; eval-toVec)
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) as V
open import Algebra.RationalOrder using (square-nonneg)

-- Σᵢ wᵢ sᵢ²
squares : ∀ {k} → List (ℚ × Poly k) → Poly (k ℕ.+ k)
squares {k} [] = zeroP (k ℕ.+ k)
squares ((w , s) ∷ rest) = addP (scale w (mulP s s)) (squares rest)

Certifies : ∀ k → Vec ℚ (suc (k ℕ.+ k)) → List (ℚ × Poly k) → Set
Certifies k c ws = PW.Pointwise _≡_ (toVec (squares {k} ws)) c × All (λ p → 0ℚ ≤ proj₁ p) ws

certifies? : ∀ k (c : Vec ℚ (suc (k ℕ.+ k))) ws → Dec (Certifies k c ws)
certifies? k c ws = PW.decidable ℚP._≟_ (toVec (squares {k} ws)) c ×? All.all? (λ p → 0ℚ ℚP.≤? proj₁ p) ws

private
  squares-nonneg : ∀ {k} (ws : List (ℚ × Poly k)) → All (λ p → 0ℚ ≤ proj₁ p) ws → ∀ r → 0ℚ ≤ eval (squares ws) r
  squares-nonneg {k} [] _ r = ℚP.≤-reflexive (sym (zero-eval (k ℕ.+ k) r))
  squares-nonneg ((w , s) ∷ rest) (w≥0 ∷ ok) r = ℚP.≤-trans
    (ℚP.+-mono-≤ term (squares-nonneg rest ok r))
    (ℚP.≤-reflexive (sym (add-eval (scale w (mulP s s)) (squares rest) r)))
    where
    term : 0ℚ ≤ eval (scale w (mulP s s)) r
    term = ℚP.≤-trans
      (ℚP.≤-trans (ℚP.≤-reflexive (sym (ℚP.*-zeroʳ w))) (ℚP.*-monoˡ-≤-nonNeg w {{ℚ.nonNegative w≥0}} (square-nonneg (eval s r))))
      (ℚP.≤-reflexive (sym (trans (scale-eval w (mulP s s) r) (cong (w *_) (mul-eval s s r)))))
      where import Data.Rational.Base as ℚ

nonneg : ∀ k (c : Vec ℚ (suc (k ℕ.+ k))) ws → Certifies k c ws → ∀ r → 0ℚ ≤ V.eval c r
nonneg k c ws (same , ok) r = subst (λ v → 0ℚ ≤ v)
  (trans (sym (eval-toVec (squares {k} ws) r)) (cong (λ v → V.eval v r) (PW.Pointwise-≡⇒≡ {xs = toVec (squares {k} ws)} {ys = c} same)))
  (squares-nonneg {k} ws ok r)
