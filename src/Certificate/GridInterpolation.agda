{-# OPTIONS --safe --without-K #-}
-- Indicator polynomials, interpolation on 𝔽_qᵏ and pointwise consequence
-- certificates, for term lists (`Certificate.Macaulay.SPoly`).
--
-- Term lists multiply by distributing over terms (`mulS`, `eval-mulS`).
-- For a ∈ 𝔽_q the Lagrange polynomial in variable j,
--   δⱼ,ₐ(x) = Π_{b ≠ a} (xⱼ − b)·(a − b)⁻¹,
-- is 1 at xⱼ = a and 0 at every other value (`eval-δ₁`); it uses only
-- inverses of nonzero elements and the enumeration of 𝔽_q, not Fermat's
-- little theorem. The product over j, δₚ = Πⱼ δⱼ,ₚⱼ, is the indicator of
-- the point p (`eval-δ`), and
--   interpolate f = Σ_{p ∈ 𝔽_qᵏ} f(p)·δₚ
-- satisfies interpolate f (x) = f(x) for every x (`eval-interpolate`).
-- Every function 𝔽_qᵏ → 𝔽_q is therefore a polynomial function.
--
-- Consequences over 𝔽_q (`decide-consequence`): for term lists F₁, …, F_s
-- and G, exactly one of the following is returned:
--   * a point x with Fᵢ(x) = 0 for all i and G(x) ≠ 0 (a counterexample);
--   * polynomials a₁, …, a_s with G(x) = Σᵢ aᵢ(x)·Fᵢ(x) at every
--     x ∈ 𝔽_qᵏ: at a point where F_i(x) ≠ 0 for the first such i, aᵢ
--     interpolates G(x)·Fᵢ(x)⁻¹.
-- The identity holds as functions on 𝔽_qᵏ; as polynomials it holds modulo
-- the field equations Xⱼ^q − Xⱼ (not proved here). The construction
-- enumerates all qᵏ points: it is a reference construction, not an
-- efficient certificate generator.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed.,
--   Cambridge University Press, 1997, Chapter 7, §1 (every function
--   𝔽_qⁿ → 𝔽_q is a polynomial function); N. Alon, Combinatorial
--   Nullstellensatz, Combin. Probab. Comput. 8 (1999).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Certificate.GridInterpolation {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_; ¬∀⇒∃¬; all?; any?)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup; replicate)
open import Data.Vec.Properties using (≡-dec; tabulate∘lookup; tabulate-cong)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as P
open import Certificate.Macaulay isField using (Ring; Exp; mono; SPoly; evalS; shift; scale; eval-shift; eval-scale; eval-++)
open CommutativeRing Ring using (_+_; _*_; -_; _-_; 0#; 1#; zeroˡ; zeroʳ; *-identityˡ; *-identityʳ; +-identityʳ; +-identityˡ; *-comm; *-assoc)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import Counting.Finite using (vectors; size; to; from; strictlyInverseˡ; strictlyInverseʳ)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open P.≡-Reasoning

------------------------------------------------------------------------
-- Products, sums and products of families of term lists

mulS : ∀ {k} → SPoly k → SPoly k → SPoly k
mulS [] r = []
mulS ((c , γ) ∷ p) r = scale c (shift γ r) ++ mulS p r

eval-mulS : ∀ {k} (p r : SPoly k) x → evalS (mulS p r) x ≡ evalS p x * evalS r x
eval-mulS [] r x = sym (zeroˡ _)
eval-mulS ((c , γ) ∷ p) r x = begin
  evalS (scale c (shift γ r) ++ mulS p r) x                 ≡⟨ eval-++ (scale c (shift γ r)) (mulS p r) x ⟩
  evalS (scale c (shift γ r)) x + evalS (mulS p r) x        ≡⟨ cong₂ _+_ (trans (eval-scale c (shift γ r) x) (cong (_*_ (c)) (eval-shift γ r x))) (eval-mulS p r x) ⟩
  c * (mono γ x * evalS r x) + evalS p x * evalS r x        ≡⟨ solve 4 (λ c m r e → c :* (m :* r) :+ e :* r := (c :* m :+ e) :* r) refl c (mono γ x) (evalS r x) (evalS p x) ⟩
  (c * mono γ x + evalS p x) * evalS r x                    ∎

constS : ∀ {k} → Fin q → SPoly k
constS {k} c = (c , replicate k 0) ∷ []

private
  mono-zero : ∀ {k} (x : Vec (Fin q) k) → mono (replicate k 0) x ≡ 1#
  mono-zero [] = refl
  mono-zero (y ∷ ys) = trans (cong (_*_ (1#)) (mono-zero ys)) (*-identityˡ 1#)

eval-constS : ∀ {k} c (x : Vec (Fin q) k) → evalS (constS c) x ≡ c
eval-constS c x = trans (+-identityʳ _) (trans (cong (_*_ (c)) (mono-zero x)) (*-identityʳ c))

-- The variable xⱼ.
unitExp : ∀ {k} → Fin k → Exp k
unitExp {suc k} F.zero = 1 ∷ replicate k 0
unitExp (F.suc j) = 0 ∷ unitExp j

varS : ∀ {k} → Fin k → SPoly k
varS j = (1# , unitExp j) ∷ []

private
  mono-unit : ∀ {k} (j : Fin k) (x : Vec (Fin q) k) → mono (unitExp j) x ≡ lookup x j
  mono-unit F.zero (y ∷ ys) = trans (cong₂ _*_ (*-identityʳ y) (mono-zero ys)) (*-identityʳ y)
  mono-unit (F.suc j) (y ∷ ys) = trans (*-identityˡ _) (mono-unit j ys)

eval-varS : ∀ {k} (j : Fin k) x → evalS (varS j) x ≡ lookup x j
eval-varS j x = trans (+-identityʳ _) (trans (*-identityˡ _) (mono-unit j x))

-- Σ and Π of a Fin-indexed family.
sumS : ∀ {k n} → (Fin n → SPoly k) → SPoly k
sumS {n = zero} f = []
sumS {n = suc n} f = f F.zero ++ sumS (λ i → f (F.suc i))

eval-sumS : ∀ {k n} (f : Fin n → SPoly k) x → evalS (sumS f) x ≡ sum (λ i → evalS (f i) x)
eval-sumS {n = zero} f x = refl
eval-sumS {n = suc n} f x = trans (eval-++ (f F.zero) _ x) (cong (_+_ (evalS (f F.zero) x)) (eval-sumS (λ i → f (F.suc i)) x))

prodS : ∀ {k n} → (Fin n → SPoly k) → SPoly k
prodS {n = zero} f = constS 1#
prodS {n = suc n} f = mulS (f F.zero) (prodS (λ i → f (F.suc i)))

private
  prod : ∀ {n} → (Fin n → Fin q) → Fin q
  prod {zero} g = 1#
  prod {suc n} g = g F.zero * prod (λ i → g (F.suc i))

  prod-ones : ∀ {n} (g : Fin n → Fin q) → (∀ i → g i ≡ 1#) → prod g ≡ 1#
  prod-ones {zero} g e = refl
  prod-ones {suc n} g e = trans (cong₂ _*_ (e F.zero) (prod-ones (λ i → g (F.suc i)) (λ i → e (F.suc i)))) (*-identityˡ 1#)

  prod-zero : ∀ {n} (g : Fin n → Fin q) i → g i ≡ 0# → prod g ≡ 0#
  prod-zero {suc n} g F.zero e = trans (cong (_* prod (λ i → g (F.suc i))) e) (zeroˡ (prod (λ i → g (F.suc i))))
  prod-zero {suc n} g (F.suc i) e = trans (cong (_*_ (g F.zero)) (prod-zero (λ i → g (F.suc i)) i e)) (zeroʳ _)

eval-prodS′ : ∀ {k n} (f : Fin n → SPoly k) x → evalS (prodS f) x ≡ prod (λ i → evalS (f i) x)
eval-prodS′ {n = zero} f x = eval-constS 1# x
eval-prodS′ {n = suc n} f x = trans (eval-mulS (f F.zero) _ x) (cong (_*_ (evalS (f F.zero) x)) (eval-prodS′ (λ i → f (F.suc i)) x))

------------------------------------------------------------------------
-- Indicator polynomials

-- A total inverse: inv0 0 = 0 and x·inv0 x = 1 for x ≠ 0.
inv0 : Fin q → Fin q
inv0 x with x ≟ 0#
... | yes _ = 0#
... | no ne = proj₁ (inverse x ne)

inv0-spec : ∀ x → x ≢ 0# → x * inv0 x ≡ 1#
inv0-spec x ne with x ≟ 0#
... | yes z = ⊥-elim (ne z)
... | no ne′ = proj₂ (inverse x ne′)

private
  δ-if : ∀ {X : Set} → Dec X → Fin q
  δ-if d = if does d then 1# else 0#

  if-yes : ∀ {X : Set} (d : Dec X) → X → δ-if d ≡ 1#
  if-yes (yes _) _ = refl
  if-yes (no ¬x) x = ⊥-elim (¬x x)

  if-no : ∀ {X : Set} (d : Dec X) → ¬ X → δ-if d ≡ 0#
  if-no (yes x) ¬x = ⊥-elim (¬x x)
  if-no (no _) _ = refl

  diff≢0 : ∀ {a b} → a ≢ b → a - b ≢ 0#
  diff≢0 {a} {b} ne z = ne (begin
    a                 ≡⟨ solve 2 (λ a b → a := (a :+ :- b) :+ b) refl a b ⟩
    (a - b) + b       ≡⟨ cong (_+ b) z ⟩
    0# + b            ≡⟨ +-identityˡ b ⟩
    b                 ∎)

  self-diff : ∀ a → a - a ≡ 0#
  self-diff a = solve 1 (λ a → a :+ :- a := con (+ 0)) refl a

-- Factor b of δⱼ,ₐ: 1 if b = a, else (a − b)⁻¹·(xⱼ − b).
factorS : ∀ {k} → Fin k → Fin q → Fin q → SPoly k
factorS j a b = if does (a ≟ b) then constS 1# else scale (inv0 (a - b)) (varS j ++ constS (- b))

δ₁ : ∀ {k} → Fin k → Fin q → SPoly k
δ₁ j a = prodS (factorS j a)

private
  factor-value : ∀ {k} (j : Fin k) a b x (d : Dec (a ≡ b)) →
    evalS (if does d then constS 1# else scale (inv0 (a - b)) (varS j ++ constS (- b))) x
      ≡ (if does d then 1# else inv0 (a - b) * (lookup x j - b))
  factor-value j a b x (yes _) = eval-constS 1# x
  factor-value j a b x (no _) = trans (eval-scale (inv0 (a - b)) (varS j ++ constS (- b)) x)
    (cong (_*_ (inv0 (a - b))) (trans (eval-++ (varS j) (constS (- b)) x) (cong₂ _+_ (eval-varS j x) (eval-constS (- b) x))))

  -- At xⱼ = a every factor is 1.
  factor-at : ∀ {k} (j : Fin k) a b x → lookup x j ≡ a → (d : Dec (a ≡ b)) →
    (if does d then 1# else inv0 (a - b) * (lookup x j - b)) ≡ 1#
  factor-at j a b x e (yes _) = refl
  factor-at j a b x e (no ne) = trans (cong (λ y → inv0 (a - b) * (y - b)) e)
    (trans (*-comm _ _) (inv0-spec (a - b) (diff≢0 ne)))

  -- At xⱼ ≠ a the factor b = xⱼ is 0.
  factor-off : ∀ {k} (j : Fin k) a x → a ≢ lookup x j → (d : Dec (a ≡ lookup x j)) →
    (if does d then 1# else inv0 (a - lookup x j) * (lookup x j - lookup x j)) ≡ 0#
  factor-off j a x ne (yes e) = ⊥-elim (ne e)
  factor-off j a x ne (no _) = trans (cong (_*_ (inv0 (a - lookup x j))) (self-diff (lookup x j))) (zeroʳ _)

eval-δ₁ : ∀ {k} (j : Fin k) a x → evalS (δ₁ j a) x ≡ δ-if (a ≟ lookup x j)
eval-δ₁ j a x = trans (eval-prodS′ (factorS j a) x) (go (a ≟ lookup x j))
  where
  go : (d : Dec (a ≡ lookup x j)) → prod (λ b → evalS (factorS j a b) x) ≡ δ-if d
  go (yes e) = prod-ones _ (λ b → trans (factor-value j a b x (a ≟ b)) (factor-at j a b x (sym e) (a ≟ b)))
  go (no ne) = prod-zero _ (lookup x j) (trans (factor-value j a (lookup x j) x (a ≟ lookup x j)) (factor-off j a x ne (a ≟ lookup x j)))

-- The indicator of the point p.
δ : ∀ {k} → Vec (Fin q) k → SPoly k
δ p = prodS (λ j → δ₁ j (lookup p j))

eval-δ : ∀ {k} (p x : Vec (Fin q) k) → evalS (δ p) x ≡ δ-if (≡-dec _≟_ p x)
eval-δ {k} p x = trans (eval-prodS′ (λ j → δ₁ j (lookup p j)) x) (go (≡-dec _≟_ p x))
  where
  go : (d : Dec (p ≡ x)) → prod (λ j → evalS (δ₁ j (lookup p j)) x) ≡ δ-if d
  go (yes refl) = prod-ones _ (λ j → trans (eval-δ₁ j (lookup p j) x) (if-yes (lookup p j ≟ lookup x j) refl))
  go (no ne) with ¬∀⇒∃¬ k (λ j → lookup p j ≡ lookup x j) (λ j → lookup p j ≟ lookup x j)
                   (λ all → ne (trans (sym (tabulate∘lookup p)) (trans (tabulate-cong all) (tabulate∘lookup x))))
  ... | j , nj = prod-zero _ j (trans (eval-δ₁ j (lookup p j) x) (if-no (lookup p j ≟ lookup x j) nj))

------------------------------------------------------------------------
-- Interpolation on the grid

private
  sum-δ : ∀ {n} (i₀ : Fin n) (g : Fin n → Fin q) → sum (λ i → δ-if (i₀ ≟ i) * g i) ≡ g i₀
  sum-δ {suc n} F.zero g = trans (cong₂ _+_ (*-identityˡ _)
    (trans (sum-cong-≋ {n} (λ i → zeroˡ _)) (zeros n))) (+-identityʳ _)
  sum-δ {suc n} (F.suc i₀) g = trans (cong₂ _+_ (zeroˡ _) (sum-δ i₀ (λ i → g (F.suc i)))) (+-identityˡ _)

module Grid (k : ℕ) where
  E = vectors q k
  N = size E

  point : Fin N → Vec (Fin q) k
  point = to E

  interpolate : (Vec (Fin q) k → Fin q) → SPoly k
  interpolate f = sumS (λ i → scale (f (point i)) (δ (point i)))

  eval-interpolate : ∀ f x → evalS (interpolate f) x ≡ f x
  eval-interpolate f x = begin
    evalS (interpolate f) x
      ≡⟨ eval-sumS (λ i → scale (f (point i)) (δ (point i))) x ⟩
    sum (λ i → evalS (scale (f (point i)) (δ (point i))) x)
      ≡⟨ sum-cong-≋ {N} (λ i → trans (eval-scale (f (point i)) (δ (point i)) x)
           (trans (cong (_*_ (f (point i))) (trans (eval-δ (point i) x) (same i))) (*-comm _ _))) ⟩
    sum (λ i → δ-if (from E x ≟ i) * f (point i))
      ≡⟨ sum-δ (from E x) (λ i → f (point i)) ⟩
    f (point (from E x))
      ≡⟨ cong f (strictlyInverseˡ E x) ⟩
    f x ∎
    where
    same : ∀ i → δ-if (≡-dec _≟_ (point i) x) ≡ δ-if (from E x ≟ i)
    same i = cong (λ b → if b then 1# else 0#) (does-⇔
      (λ e → trans (cong (from E) (sym e)) (strictlyInverseʳ E i))
      (λ e → trans (cong (to E) (sym e)) (strictlyInverseˡ E x))
      (≡-dec _≟_ (point i) x) (from E x ≟ i))
      where open import Counting.Finite using (does-⇔)

  ----------------------------------------------------------------------
  -- Pointwise consequence certificates

  module Consequence {s} (F : Fin s → SPoly k) (G : SPoly k) where

    CommonZero : Vec (Fin q) k → Set
    CommonZero x = ∀ r → evalS (F r) x ≡ 0#

    Counterexample : Vec (Fin q) k → Set
    Counterexample x = CommonZero x × evalS G x ≢ 0#

    private
      nonzero? : ∀ x → Dec (Σ (Fin s) λ r → evalS (F r) x ≢ 0#)
      nonzero? x = any? (λ r → ¬? (evalS (F r) x ≟ 0#))
        where open import Relation.Nullary.Decidable using (¬?)

      coeffAt : Fin s → (x : Vec (Fin q) k) → Dec (Σ (Fin s) λ r → evalS (F r) x ≢ 0#) → Fin q
      coeffAt r x (yes (r′ , _)) = if does (r′ ≟ᶠ r) then evalS G x * inv0 (evalS (F r) x) else 0#
        where open import Data.Fin.Properties using () renaming (_≟_ to _≟ᶠ_)
      coeffAt r x (no _) = 0#

    -- The certificate coefficients aᵣ.
    coefficient : Fin s → SPoly k
    coefficient r = interpolate (λ x → coeffAt r x (nonzero? x))

    -- The coefficient is the interpolant of a function on the grid.
    coefficient-interpolates : ∀ r → Σ (Vec (Fin q) k → Fin q) λ f → coefficient r ≡ interpolate f
    coefficient-interpolates r = (λ x → coeffAt r x (nonzero? x)) , refl

    private
      if-mul : ∀ (b : Data.Bool.Base.Bool) u v → (if b then u else 0#) * v ≡ (if b then 1# else 0#) * (u * v)
      if-mul Data.Bool.Base.true u v = sym (*-identityˡ _)
      if-mul Data.Bool.Base.false u v = trans (zeroˡ v) (sym (zeroˡ _))
      import Data.Bool.Base

      combine-at : ∀ x → ¬ Counterexample x → (d : Dec (Σ (Fin s) λ r → evalS (F r) x ≢ 0#)) →
        sum (λ r → coeffAt r x d * evalS (F r) x) ≡ evalS G x
      combine-at x ok (yes (r′ , ne)) = begin
        sum (λ r → (if does (r′ ≟ᶠ r) then evalS G x * inv0 (evalS (F r) x) else 0#) * evalS (F r) x)
          ≡⟨ sum-cong-≋ {s} (λ r → if-mul (does (r′ ≟ᶠ r)) _ _) ⟩
        sum (λ r → δ-if (r′ ≟ᶠ r) * (evalS G x * inv0 (evalS (F r) x) * evalS (F r) x))
          ≡⟨ sum-δ r′ (λ r → evalS G x * inv0 (evalS (F r) x) * evalS (F r) x) ⟩
        evalS G x * inv0 (evalS (F r′) x) * evalS (F r′) x
          ≡⟨ solve 3 (λ g i f → g :* i :* f := g :* (f :* i)) refl (evalS G x) (inv0 (evalS (F r′) x)) (evalS (F r′) x) ⟩
        evalS G x * (evalS (F r′) x * inv0 (evalS (F r′) x))
          ≡⟨ cong (_*_ (evalS G x)) (inv0-spec _ ne) ⟩
        evalS G x * 1#
          ≡⟨ *-identityʳ _ ⟩
        evalS G x ∎
        where open import Data.Fin.Properties using () renaming (_≟_ to _≟ᶠ_)
      combine-at x ok (no none) = trans (trans (sum-cong-≋ {s} (λ r → zeroˡ _)) (zeros s)) (sym G0)
        where
        zero-at : CommonZero x
        zero-at r with evalS (F r) x ≟ 0#
        ... | yes z = z
        ... | no nz = ⊥-elim (none (r , nz))
        G0 : evalS G x ≡ 0#
        G0 with evalS G x ≟ 0#
        ... | yes z = z
        ... | no nz = ⊥-elim (ok (zero-at , nz))

    -- G(x) = Σᵣ aᵣ(x)·Fᵣ(x) at every point without a counterexample.
    certificate-at : ∀ x → ¬ Counterexample x → sum (λ r → evalS (coefficient r) x * evalS (F r) x) ≡ evalS G x
    certificate-at x ok = trans (sum-cong-≋ {s} (λ r → cong (_* evalS (F r) x) (eval-interpolate _ x))) (combine-at x ok (nonzero? x))

    -- Either a counterexample point, or coefficients with G = Σ aᵣ Fᵣ on all of 𝔽_qᵏ.
    decide-consequence : (Σ (Vec (Fin q) k) Counterexample) ⊎
      (∀ x → sum (λ r → evalS (coefficient r) x * evalS (F r) x) ≡ evalS G x)
    decide-consequence with any? (λ i → bad? (point i))
      where
      open import Relation.Nullary.Decidable using (_×?_; ¬?)
      bad? : ∀ x → Dec (Counterexample x)
      bad? x = all? (λ r → evalS (F r) x ≟ 0#) ×? ¬? (evalS G x ≟ 0#)
    ... | yes (i , bad) = inj₁ (point i , bad)
    ... | no none = inj₂ (λ x → certificate-at x (λ bad → none (from E x , subst Counterexample (sym (strictlyInverseˡ E x)) bad)))
