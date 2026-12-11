{-# OPTIONS --safe --without-K #-}
-- Rational Bernstein certificates for polynomial bounds on an interval.
--
-- For P(r) = Σ_k c_k r^k, an interval [lo, hi] and a candidate coefficient
-- vector b = (b₀, …, b_d), the checker `certifies` compares two
-- polynomials in t exactly, coefficient by coefficient:
--   P(lo + (hi − lo)·t)           (`shifted`, by Horner's rule), and
--   the de Casteljau combination of b (`casteljauP`): d rounds of
--   bᵢ ↦ (1 − t)·bᵢ + t·bᵢ₊₁ on polynomials in t.
-- The latter is Σᵢ bᵢ·C(d,i) tⁱ(1 − t)^(d−i), the polynomial with Bernstein
-- coefficients b (Farouki, "The Bernstein polynomial basis: a centennial
-- retrospective", CAGD 29 (2012), §2). The binomial form is not needed here.
--
-- `upper`/`lower`: if the check succeeds and every bᵢ ≤ M (resp. ≥ m), then
-- P(lo + (hi − lo)t) ≤ M (resp. ≥ m) for 0 ≤ t ≤ 1. Proof: evaluation is a
-- ring homomorphism (`Polynomial.DenseLaws`), so the checked identity holds
-- at every t; each de Casteljau round is a convex combination, which
-- preserves the bound (`convex-upper`, `convex-lower`).
--
-- The coefficients b come from an untrusted generator (`coefficients`, the
-- formula of `bernCoeffQ`) or any external tool; only the check is trusted.
-- Source: symmetric-q-stability-lean, browse/YuQ9/Base97/BernsteinUr.lean,
--   `bernCoeffQ`, `evalPoly_eq_sum_bernCoeff`, `evalPoly_le_of_bernCoeff_le`
--   (constructive counterpart: exact identity check instead of the
--   closed-form coefficient theorem; the bound theorem is the same).
-- A bound on P says nothing about whether the inputs of an application
-- (e.g. a probability parameter) satisfy the interval hypothesis.
module Rational.Bernstein where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _*_; -_; _-_; NonNegative)
import Data.Rational.Properties as ℚP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Relation.Nullary.Decidable using (Dec; does; toWitness; True)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Polynomial.Dense ℚP.+-*-commutativeRing using (Poly; con; _▹_; eval; mulP; addP; plusP)
open import Polynomial.DenseLaws ℚP.+-*-commutativeRing using (mul-eval; add-eval; plus-eval; toVec; eval-toVec)
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) as V
open import Ring.IntegerSolver ℚP.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; _:-_; :-_)
  renaming (con to κ)

------------------------------------------------------------------------
-- Numeric de Casteljau.

combine : ℚ → ℚ → ℚ → ℚ
combine t a b = (1ℚ - t) * a + t * b

round : ∀ {n} → ℚ → Vec ℚ (suc n) → Vec ℚ n
round t (a ∷ [])     = []
round t (a ∷ b ∷ bs) = combine t a b ∷ round t (b ∷ bs)

casteljau : ∀ n → ℚ → Vec ℚ (suc n) → ℚ
casteljau zero    t (a ∷ []) = a
casteljau (suc n) t bs       = casteljau n t (round t bs)

------------------------------------------------------------------------
-- Convex combinations preserve bounds.

private
  one-minus : ∀ {t} → t ≤ 1ℚ → 0ℚ ≤ 1ℚ - t
  one-minus {t} t≤1 = subst (_≤ 1ℚ - t) (ℚP.+-inverseʳ t) (ℚP.+-monoˡ-≤ (- t) t≤1)

  scaled : ∀ {s a M} → 0ℚ ≤ s → a ≤ M → s * a ≤ s * M
  scaled {s} 0≤s a≤M = ℚP.*-monoˡ-≤-nonNeg s {{ℚ.nonNegative 0≤s}} a≤M

  split : ∀ t M → (1ℚ - t) * M + t * M ≡ M
  split t M = solve 2 (λ t M → (κ (+ 1) :- t) :* M :+ t :* M := M) refl t M

convex-upper : ∀ {t a b M} → 0ℚ ≤ t → t ≤ 1ℚ → a ≤ M → b ≤ M → combine t a b ≤ M
convex-upper {t} {M = M} 0≤t t≤1 a≤M b≤M =
  subst (combine t _ _ ≤_) (split t M) (ℚP.+-mono-≤ (scaled (one-minus t≤1) a≤M) (scaled 0≤t b≤M))

convex-lower : ∀ {t a b m} → 0ℚ ≤ t → t ≤ 1ℚ → m ≤ a → m ≤ b → m ≤ combine t a b
convex-lower {t} {m = m} 0≤t t≤1 m≤a m≤b =
  subst (_≤ combine t _ _) (split t m) (ℚP.+-mono-≤ (scaled (one-minus t≤1) m≤a) (scaled 0≤t m≤b))

private
  round-upper : ∀ {n t M} (bs : Vec ℚ (suc n)) → 0ℚ ≤ t → t ≤ 1ℚ → All (_≤ M) bs → All (_≤ M) (round t bs)
  round-upper (a ∷ []) _ _ _ = []
  round-upper (a ∷ b ∷ bs) h₀ h₁ (pa ∷ pb ∷ ps) = convex-upper h₀ h₁ pa pb ∷ round-upper (b ∷ bs) h₀ h₁ (pb ∷ ps)

  round-lower : ∀ {n t m} (bs : Vec ℚ (suc n)) → 0ℚ ≤ t → t ≤ 1ℚ → All (m ≤_) bs → All (m ≤_) (round t bs)
  round-lower (a ∷ []) _ _ _ = []
  round-lower (a ∷ b ∷ bs) h₀ h₁ (pa ∷ pb ∷ ps) = convex-lower h₀ h₁ pa pb ∷ round-lower (b ∷ bs) h₀ h₁ (pb ∷ ps)

casteljau-upper : ∀ n {t M} (bs : Vec ℚ (suc n)) → 0ℚ ≤ t → t ≤ 1ℚ → All (_≤ M) bs → casteljau n t bs ≤ M
casteljau-upper zero (a ∷ []) _ _ (p ∷ []) = p
casteljau-upper (suc n) bs h₀ h₁ ps = casteljau-upper n (round _ bs) h₀ h₁ (round-upper bs h₀ h₁ ps)

casteljau-lower : ∀ n {t m} (bs : Vec ℚ (suc n)) → 0ℚ ≤ t → t ≤ 1ℚ → All (m ≤_) bs → m ≤ casteljau n t bs
casteljau-lower zero (a ∷ []) _ _ (p ∷ []) = p
casteljau-lower (suc n) bs h₀ h₁ ps = casteljau-lower n (round _ bs) h₀ h₁ (round-lower bs h₀ h₁ ps)

------------------------------------------------------------------------
-- Symbolic de Casteljau and the shifted polynomial, as polynomials in t.

private
  1-t : Poly 1
  1-t = 1ℚ ▹ con (- 1ℚ)

  t-poly : Poly 1
  t-poly = 0ℚ ▹ con 1ℚ

roundP : ∀ {j n} → Vec (Poly j) (suc n) → Vec (Poly (suc j)) n
roundP (a ∷ [])     = []
roundP (a ∷ b ∷ bs) = addP (mulP 1-t a) (mulP t-poly b) ∷ roundP (b ∷ bs)

casteljauP : ∀ {j} n → Vec (Poly j) (suc n) → Poly (j ℕ.+ n)
casteljauP {j} zero (a ∷ []) = subst Poly (sym (ℕP.+-identityʳ j)) a
casteljauP {j} (suc n) bs = subst Poly (sym (ℕP.+-suc j n)) (casteljauP n (roundP bs))

-- P(lo + w·t) for P with coefficients c (lowest first).
shifted : ∀ {d} → ℚ → ℚ → Vec ℚ (suc d) → Poly d
shifted lo w (c ∷ [])     = con c
shifted lo w (c ∷ c′ ∷ cs) = plusP (con c) (mulP (lo ▹ con w) (shifted lo w (c′ ∷ cs)))

private
  eval-subst : ∀ {m n} (e : m ≡ n) (p : Poly m) x → eval (subst Poly e p) x ≡ eval p x
  eval-subst refl p x = refl

  eval-1-t : ∀ t → eval 1-t t ≡ 1ℚ - t
  eval-1-t t = solve 1 (λ t → κ (+ 1) :+ t :* (:- κ (+ 1)) := κ (+ 1) :- t) refl t

  eval-t : ∀ t → eval t-poly t ≡ t
  eval-t t = solve 1 (λ t → κ (+ 0) :+ t :* κ (+ 1) := t) refl t

  eval-round : ∀ {j n} (bs : Vec (Poly j) (suc n)) t →
    map (λ p → eval p t) (roundP bs) ≡ round t (map (λ p → eval p t) bs)
  eval-round (a ∷ []) t = refl
  eval-round (a ∷ b ∷ bs) t = cong₂ _∷_
    (trans (add-eval (mulP 1-t a) (mulP t-poly b) t)
      (cong₂ _+_ (trans (mul-eval 1-t a t) (cong (_* eval a t) (eval-1-t t)))
                 (trans (mul-eval t-poly b t) (cong (_* eval b t) (eval-t t)))))
    (eval-round (b ∷ bs) t)

eval-casteljauP : ∀ {j} n (bs : Vec (Poly j) (suc n)) t → eval (casteljauP n bs) t ≡ casteljau n t (map (λ p → eval p t) bs)
eval-casteljauP {j} zero (a ∷ []) t = eval-subst (sym (ℕP.+-identityʳ j)) a t
eval-casteljauP {j} (suc n) bs t = trans (eval-subst (sym (ℕP.+-suc j n)) (casteljauP n (roundP bs)) t)
  (trans (eval-casteljauP n (roundP bs) t) (cong (casteljau n t) (eval-round bs t)))

eval-shifted : ∀ {d} lo w (c : Vec ℚ (suc d)) t → eval (shifted lo w c) t ≡ V.eval c (lo + w * t)
eval-shifted lo w (c ∷ []) t = solve 2 (λ c x → c := c :+ x :* κ (+ 0)) refl c (lo + w * t)
eval-shifted lo w (c ∷ c′ ∷ cs) t = trans (plus-eval (con c) (mulP (lo ▹ con w) (shifted lo w (c′ ∷ cs))) t)
  (cong (λ u → c + u) (trans (mul-eval (lo ▹ con w) (shifted lo w (c′ ∷ cs)) t)
    (cong₂ _*_ (cong (λ u → lo + u) (ℚP.*-comm t w)) (eval-shifted lo w (c′ ∷ cs) t))))

------------------------------------------------------------------------
-- The certificate check and its soundness.

-- P(lo + (hi − lo)t) and the Bernstein form of b agree coefficientwise.
Certifies : ∀ {d} → ℚ → ℚ → Vec ℚ (suc d) → Vec ℚ (suc d) → Set
Certifies {d} lo hi c b = PW.Pointwise _≡_ (toVec (shifted lo (hi - lo) c)) (toVec (casteljauP {0} d (map con b)))

certifies? : ∀ {d} lo hi (c b : Vec ℚ (suc d)) → Dec (Certifies lo hi c b)
certifies? lo hi c b = PW.decidable ℚP._≟_ _ _

private
  values : ∀ {n} (b : Vec ℚ n) t → map (λ p → eval p t) (map con b) ≡ b
  values [] t = refl
  values (a ∷ b) t = cong (a ∷_) (values b t)

-- A checked certificate gives the exact identity at every t.
identity : ∀ {d} lo hi (c b : Vec ℚ (suc d)) → Certifies lo hi c b →
  ∀ t → V.eval c (lo + (hi - lo) * t) ≡ casteljau d t b
identity {d} lo hi c b cert t = trans (sym (eval-shifted lo (hi - lo) c t))
  (trans (sym (eval-toVec (shifted lo (hi - lo) c) t))
  (trans (cong (λ v → V.eval v t) (PW.Pointwise-≡⇒≡ cert))
  (trans (eval-toVec (casteljauP {0} d (map con b)) t)
  (trans (eval-casteljauP d (map con b) t) (cong (casteljau d t) (values b t))))))

upper : ∀ {d} lo hi (c b : Vec ℚ (suc d)) → Certifies lo hi c b → ∀ {M t} →
  All (_≤ M) b → 0ℚ ≤ t → t ≤ 1ℚ → V.eval c (lo + (hi - lo) * t) ≤ M
upper {d} lo hi c b cert {M} {t} ps h₀ h₁ =
  subst (_≤ M) (sym (identity lo hi c b cert t)) (casteljau-upper d b h₀ h₁ ps)

lower : ∀ {d} lo hi (c b : Vec ℚ (suc d)) → Certifies lo hi c b → ∀ {m t} →
  All (m ≤_) b → 0ℚ ≤ t → t ≤ 1ℚ → m ≤ V.eval c (lo + (hi - lo) * t)
lower {d} lo hi c b cert {m} {t} ps h₀ h₁ =
  subst (m ≤_) (sym (identity lo hi c b cert t)) (casteljau-lower d b h₀ h₁ ps)

------------------------------------------------------------------------
-- Untrusted generator: the closed-form Bernstein coefficients
--   aⱼ = Σ_{k ≥ j} c_k C(k,j) lo^(k−j) (hi − lo)^j,
--   bᵢ = Σ_{j ≤ i} aⱼ C(i,j) / C(d,j)                  (`bernCoeffQ`).
-- Its output is only used through `certifies?`.

module Generator where
  open import Data.Nat.Combinatorics using (_C_)
  open import Data.Fin.Base using (Fin; toℕ)
  open import Data.Vec.Base using (tabulate; lookup)
  open import Data.List.Base as List using (List; upTo; foldr)

  private
    pow : ℚ → ℕ → ℚ
    pow x zero = 1ℚ
    pow x (suc n) = x * pow x n

    frac : ℕ → ℕ → ℚ
    frac n zero = 0ℚ
    frac n (suc m) = + n ℚ./ suc m

    Σ[_<_] : (ℕ → ℚ) → ℕ → ℚ
    Σ[ f < n ] = foldr (λ i acc → f i + acc) 0ℚ (upTo n)

    -- q if j ≤ k, else 0
    if′ : ℕ → ℕ → ℚ → ℚ
    if′ j k q = if j ℕ.≤ᵇ k then q else 0ℚ

    at : ∀ {n} → Vec ℚ n → ℕ → ℚ
    at [] _ = 0ℚ
    at (x ∷ xs) zero = x
    at (x ∷ xs) (suc i) = at xs i

  coefficients : ∀ d → ℚ → ℚ → Vec ℚ (suc d) → Vec ℚ (suc d)
  coefficients d lo hi c = tabulate λ i → Σ[ (λ j → if′ j (toℕ i) (a j * frac (toℕ i C j) (d C j))) < suc (toℕ i) ]
    where
    w = hi - lo
    a : ℕ → ℚ
    a j = Σ[ (λ k → if′ j k (at c k * (+ (k C j) ℚ./ 1) * pow lo (k ℕ.∸ j) * pow w j)) < suc d ]
