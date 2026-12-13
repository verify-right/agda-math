{-# OPTIONS --safe --without-K #-}
-- Macaulay matrices and bounded Nullstellensatz certificates (soundness).
--
-- Polynomials in k variables over a commutative ring are lists of terms
-- c·x^γ with exponent vectors γ ∈ ℕ^k (`SPoly`, `evalS`). Multiplying by a
-- monomial adds exponents, so evaluation satisfies
--   evalS(x^α·F)(x) = x^α · evalS(F)(x)                     (`eval-shift`).
-- A combination Σ_ρ g_ρ·x^(α_ρ)·F_(i_ρ) of shifted polynomials vanishes at
-- every common zero of the Fᵢ (`eval-combine`, `vanish`).
-- Columns are the monomials of a box {β : βⱼ ≤ D} (enumerated by
-- `Counting.Finite.vectors`); `coeffs p` is the coefficient vector of p on
-- the box, and for p supported in the box
--   Σ_β coeffs(p)_β·x^β = evalS(p)(x)                       (`eval-coeffs`).
-- The Macaulay matrix has row ρ = coeffs(x^(α_ρ)·F_(i_ρ)) (`macaulay`,
-- entry formula `macaulay-apply`: the sum of the coefficients of F_(i_ρ)
-- at exponents γ with α_ρ + γ = β). A vector g·M in its row span is the
-- coefficient vector of the combination (`row-combination`), so it
-- evaluates to 0 at every common zero (`row-mem-zero`). In particular, if
-- g·M is the coefficient vector of the constant 1, the Fᵢ have no common
-- zero in any nontrivial ring (`refutes`). If g·M is the coefficient
-- vector of a polynomial G in the box, then G = Σ_ρ g_ρ·x^(α_ρ)·F_(i_ρ)
-- and G vanishes at every common zero (`consequence`).
-- This is soundness of a degree-bounded certificate only: it does not
-- assert that a certificate exists (the effective Nullstellensatz).
-- Constructive counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/EffectiveNull/Certificate.lean,
--   `macaulayMatrix_apply`, `coefficientRow_sum_mul_mem`,
--   `aeval_eq_zero_of_row_mem`.
-- Reference: D. Lazard, Gröbner bases, Gaussian elimination and resolution
--   of systems of algebraic equations, EUROCAL 1983 (Macaulay matrices);
--   W. D. Brownawell, Bounds for the degrees in the Nullstellensatz,
--   Annals of Math. 126 (1987) (degree bounds; not formalized here).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Certificate.Macaulay {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties as ℕP using ()
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective) renaming (_≟_ to _≟ᶠ_)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; zipWith)
open import Data.Vec.Properties using (≡-dec)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (yes; no; does; ¬_)
import Relation.Nullary
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Relation.Binary.PropositionalEquality as P
open import Counting.Finite using (vectors; to; from; size; strictlyInverseˡ; strictlyInverseʳ; does-⇔)

Ring : CommutativeRing _ _
Ring = record { isCommutativeRing = isRing }
open CommutativeRing Ring using (_+_; _*_; 0#; 1#; +-identityʳ; +-identityˡ; zeroʳ; zeroˡ; *-identityʳ; *-comm)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_; ^-homo-*)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm) renaming (sum-replicate-zero to zeros)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (*-distribˡ-sum; *-distribʳ-sum)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; con)
open import Data.Integer.Base using (+_)
open P.≡-Reasoning

------------------------------------------------------------------------
-- Monomials and sparse polynomials

Exp : ℕ → Set
Exp k = Vec ℕ k

_+ᵉ_ : ∀ {k} → Exp k → Exp k → Exp k
_+ᵉ_ = zipWith ℕ._+_

-- x^γ = Π_j x_j^γ_j.
mono : ∀ {k} → Exp k → Vec A k → A
mono [] [] = 1#
mono (e ∷ es) (x ∷ xs) = x ^ e * mono es xs

mono-+ : ∀ {k} (α γ : Exp k) x → mono (α +ᵉ γ) x ≡ mono α x * mono γ x
mono-+ [] [] [] = sym (*-identityʳ 1#)
mono-+ (a ∷ α) (c ∷ γ) (x ∷ xs) = begin
  x ^ (a ℕ.+ c) * mono (α +ᵉ γ) xs              ≡⟨ cong₂ _*_ (^-homo-* x a c) (mono-+ α γ xs) ⟩
  (x ^ a * x ^ c) * (mono α xs * mono γ xs)     ≡⟨ solve 4 (λ p q r s → (p :* q) :* (r :* s) := (p :* r) :* (q :* s)) refl (x ^ a) (x ^ c) (mono α xs) (mono γ xs) ⟩
  (x ^ a * mono α xs) * (x ^ c * mono γ xs)     ∎

SPoly : ℕ → Set
SPoly k = List (A × Exp k)

evalS : ∀ {k} → SPoly k → Vec A k → A
evalS [] x = 0#
evalS ((c , γ) ∷ p) x = c * mono γ x + evalS p x

-- x^α·p and g·p.
shift : ∀ {k} → Exp k → SPoly k → SPoly k
shift α = map (λ t → proj₁ t , α +ᵉ proj₂ t)

scale : ∀ {k} → A → SPoly k → SPoly k
scale g = map (λ t → g * proj₁ t , proj₂ t)

eval-shift : ∀ {k} α (p : SPoly k) x → evalS (shift α p) x ≡ mono α x * evalS p x
eval-shift α [] x = sym (zeroʳ _)
eval-shift α ((c , γ) ∷ p) x = trans (cong₂ _+_ (cong (c *_) (mono-+ α γ x)) (eval-shift α p x))
  (solve 4 (λ c m n e → c :* (m :* n) :+ m :* e := m :* (c :* n :+ e)) refl c (mono α x) (mono γ x) (evalS p x))

eval-scale : ∀ {k} g (p : SPoly k) x → evalS (scale g p) x ≡ g * evalS p x
eval-scale g [] x = sym (zeroʳ _)
eval-scale g ((c , γ) ∷ p) x = trans (cong (λ t → (g * c) * mono γ x + t) (eval-scale g p x))
  (solve 4 (λ g c m e → (g :* c) :* m :+ g :* e := g :* (c :* m :+ e)) refl g c (mono γ x) (evalS p x))

eval-++ : ∀ {k} (p p′ : SPoly k) x → evalS (p ++ p′) x ≡ evalS p x + evalS p′ x
eval-++ [] p′ x = sym (+-identityˡ _)
eval-++ ((c , γ) ∷ p) p′ x = trans (cong (λ t → c * mono γ x + t) (eval-++ p p′ x))
  (solve 3 (λ a b e → a :+ (b :+ e) := (a :+ b) :+ e) refl (c * mono γ x) (evalS p x) (evalS p′ x))

------------------------------------------------------------------------
-- Combinations of shifted polynomials

module System {k s r : ℕ} (F : Fin s → SPoly k) (which : Fin r → Fin s) (α : Fin r → Exp k) where

  -- Row ρ is x^(α ρ)·F(which ρ).
  shifted : Fin r → SPoly k
  shifted ρ = shift (α ρ) (F (which ρ))

  combine : ∀ {r′} → (Fin r′ → SPoly k) → (Fin r′ → A) → SPoly k
  combine {zero} P g = []
  combine {suc r′} P g = scale (g Fin.zero) (P Fin.zero) ++ combine (λ ρ → P (Fin.suc ρ)) (λ ρ → g (Fin.suc ρ))

  eval-combine : ∀ {r′} (P : Fin r′ → SPoly k) g x → evalS (combine P g) x ≡ sum (λ ρ → g ρ * evalS (P ρ) x)
  eval-combine {zero} P g x = refl
  eval-combine {suc r′} P g x = trans (eval-++ (scale (g Fin.zero) (P Fin.zero)) (combine (λ ρ → P (Fin.suc ρ)) (λ ρ → g (Fin.suc ρ))) x) (cong₂ _+_ (eval-scale (g Fin.zero) (P Fin.zero) x)
    (eval-combine (λ ρ → P (Fin.suc ρ)) (λ ρ → g (Fin.suc ρ)) x))

  CommonZero : Vec A k → Set
  CommonZero x = ∀ i → evalS (F i) x ≡ 0#

  -- Σ g_ρ·x^(α_ρ)·F_(i_ρ) vanishes at common zeros.
  vanish : ∀ g x → CommonZero x → evalS (combine shifted g) x ≡ 0#
  vanish g x z = trans (eval-combine shifted g x)
    (trans (sum-cong-≋ (λ ρ → trans (cong (g ρ *_) (trans (eval-shift (α ρ) (F (which ρ)) x) (trans (cong (mono (α ρ) x *_) (z (which ρ))) (zeroʳ _)))) (zeroʳ _)))
           (zeros r))

------------------------------------------------------------------------
-- Coefficient vectors on a box of monomials

module Box (k D : ℕ) where
  private
    B = vectors (suc D) k

  N : ℕ
  N = size B

  -- The exponent of column j.
  col : Fin N → Exp k
  col j = Vec.map toℕ (to B j)

  col-injective : ∀ {i j} → col i ≡ col j → i ≡ j
  col-injective {i} {j} e = trans (sym (strictlyInverseʳ B i)) (trans (cong (from B) (map-toℕ-injective (to B i) (to B j) e)) (strictlyInverseʳ B j))
    where
    map-toℕ-injective : ∀ {n} (u v : Vec (Fin (suc D)) n) → Vec.map toℕ u ≡ Vec.map toℕ v → u ≡ v
    map-toℕ-injective [] [] _ = refl
    map-toℕ-injective (a ∷ u) (b ∷ v) e = cong₂ _∷_ (toℕ-injective (cong Vec.head e)) (map-toℕ-injective u v (cong Vec.tail e))

  -- γ lies in the box, as column j.
  InBox : Exp k → Set
  InBox γ = Σ (Fin N) λ j → col j ≡ γ

  Supported : SPoly k → Set
  Supported = All (λ t → InBox (proj₂ t))

  -- Exponent vectors with every entry ≤ D lie in the box.
  inBox : ∀ γ → (∀ i → Vec.lookup γ i ℕ.≤ D) → InBox γ
  inBox γ h = from B v , trans (cong (Vec.map toℕ) (strictlyInverseˡ B v)) eq
    where
    fit : ∀ {n} (γ : Exp n) → (∀ i → Vec.lookup γ i ℕ.≤ D) → Σ (Vec (Fin (suc D)) n) λ v → Vec.map toℕ v ≡ γ
    fit [] h = [] , refl
    fit (e ∷ γ) h with fit γ (λ i → h (Fin.suc i))
    ... | v , eq = Fin.fromℕ< (ℕ.s≤s (h Fin.zero)) ∷ v , cong₂ _∷_ (toℕ-fromℕ< (ℕ.s≤s (h Fin.zero))) eq
      where open import Data.Fin.Properties using (toℕ-fromℕ<)
    v = proj₁ (fit γ h)
    eq = proj₂ (fit γ h)

  _≟ᵉ_ : (α γ : Exp k) → Relation.Nullary.Dec (α ≡ γ)
  _≟ᵉ_ = ≡-dec ℕP._≟_

  -- Coefficient of p at column j.
  coeffs : SPoly k → Fin N → A
  coeffs [] j = 0#
  coeffs ((c , γ) ∷ p) j = (if does (γ ≟ᵉ col j) then c else 0#) + coeffs p j

  evalBox : (Fin N → A) → Vec A k → A
  evalBox v x = sum (λ j → v j * mono (col j) x)

  private
    -- Σ_j [j₀ = j]·f j = f j₀.
    sum-δ : ∀ {n} (j₀ : Fin n) (f : Fin n → A) → sum (λ j → (if does (j₀ ≟ᶠ j) then 1# else 0#) * f j) ≡ f j₀
    sum-δ {suc n} Fin.zero f = trans (cong₂ _+_ (trans (*-comm _ _) (*-identityʳ _))
      (trans (sum-cong-≋ {n} (λ j → zeroˡ _)) (zeros n))) (+-identityʳ _)
    sum-δ {suc n} (Fin.suc j₀) f = trans (cong₂ _+_ (zeroˡ _) (sum-δ j₀ (λ j → f (Fin.suc j)))) (+-identityˡ _)

    one-term : ∀ c γ → InBox γ → ∀ x → evalBox (λ j → if does (γ ≟ᵉ col j) then c else 0#) x ≡ c * mono γ x
    one-term c γ (j₀ , e) x = begin
      sum (λ j → (if does (γ ≟ᵉ col j) then c else 0#) * mono (col j) x)
        ≡⟨ sum-cong-≋ (λ j → step j) ⟩
      sum (λ j → (if does (j₀ ≟ᶠ j) then 1# else 0#) * (c * mono (col j) x))
        ≡⟨ sum-δ j₀ (λ j → c * mono (col j) x) ⟩
      c * mono (col j₀) x
        ≡⟨ cong (λ γ′ → c * mono γ′ x) e ⟩
      c * mono γ x ∎
      where
      step : ∀ j → (if does (γ ≟ᵉ col j) then c else 0#) * mono (col j) x ≡ (if does (j₀ ≟ᶠ j) then 1# else 0#) * (c * mono (col j) x)
      step j with γ ≟ᵉ col j | j₀ ≟ᶠ j
      ... | yes _ | yes _ = solve 2 (λ c m → c :* m := con (+ 1) :* (c :* m)) refl c (mono (col j) x)
      ... | no _ | no _ = trans (zeroˡ _) (sym (zeroˡ _))
      ... | yes γ≡ | no ne = Data.Empty.⊥-elim (ne (col-injective (trans e γ≡)))
        where import Data.Empty
      ... | no ne | yes refl = Data.Empty.⊥-elim (ne (sym e))
        where import Data.Empty

  eval-coeffs : ∀ p → Supported p → ∀ x → evalBox (coeffs p) x ≡ evalS p x
  eval-coeffs [] [] x = trans (sum-cong-≋ {N} (λ j → zeroˡ (mono (col j) x))) (zeros N)
  eval-coeffs ((c , γ) ∷ p) (inb ∷ sp) x = begin
    sum (λ j → ((if does (γ ≟ᵉ col j) then c else 0#) + coeffs p j) * mono (col j) x)
      ≡⟨ sum-cong-≋ (λ j → CommutativeRing.distribʳ Ring (mono (col j) x) _ _) ⟩
    sum (λ j → (if does (γ ≟ᵉ col j) then c else 0#) * mono (col j) x + coeffs p j * mono (col j) x)
      ≡⟨ ∑-distrib-+ {N} _ _ ⟩
    evalBox (λ j → if does (γ ≟ᵉ col j) then c else 0#) x + evalBox (coeffs p) x
      ≡⟨ cong₂ _+_ (one-term c γ inb x) (eval-coeffs p sp x) ⟩
    c * mono γ x + evalS p x ∎

  coeffs-++ : ∀ p p′ j → coeffs (p ++ p′) j ≡ coeffs p j + coeffs p′ j
  coeffs-++ [] p′ j = sym (+-identityˡ _)
  coeffs-++ ((c , γ) ∷ p) p′ j = trans (cong (λ t → (if does (γ ≟ᵉ col j) then c else 0#) + t) (coeffs-++ p p′ j))
    (solve 3 (λ a b e → a :+ (b :+ e) := (a :+ b) :+ e) refl _ (coeffs p j) (coeffs p′ j))

  coeffs-scale : ∀ g p j → coeffs (scale g p) j ≡ g * coeffs p j
  coeffs-scale g [] j = sym (zeroʳ _)
  coeffs-scale g ((c , γ) ∷ p) j = trans (cong₂ _+_ (lemma (does (γ ≟ᵉ col j))) (coeffs-scale g p j))
    (sym (CommutativeRing.distribˡ Ring g _ _))
    where
    lemma : ∀ b → (if b then g * c else 0#) ≡ g * (if b then c else 0#)
    lemma Data.Bool.Base.true = refl
    lemma Data.Bool.Base.false = sym (zeroʳ g)
      where import Data.Bool.Base

  ----------------------------------------------------------------------
  -- The Macaulay matrix

  module Macaulay {s r} (F : Fin s → SPoly k) (which : Fin r → Fin s) (α : Fin r → Exp k) where
    open System F which α public

    macaulay : Fin r → Fin N → A
    macaulay ρ = coeffs (shifted ρ)

    -- Entry (ρ, β): the coefficients of F_(i_ρ) at exponents γ with α_ρ + γ = β.
    macaulay-apply : ∀ ρ j → macaulay ρ j ≡ coeffs (shift (α ρ) (F (which ρ))) j
    macaulay-apply ρ j = refl

    -- g·M.
    rowComb : (Fin r → A) → Fin N → A
    rowComb g j = sum (λ ρ → g ρ * macaulay ρ j)

    row-combination : ∀ {r′} (P : Fin r′ → SPoly k) g j → coeffs (combine P g) j ≡ sum (λ ρ → g ρ * coeffs (P ρ) j)
    row-combination {zero} P g j = refl
    row-combination {suc r′} P g j = trans (coeffs-++ (scale (g Fin.zero) (P Fin.zero)) (combine (λ ρ → P (Fin.suc ρ)) (λ ρ → g (Fin.suc ρ))) j) (cong₂ _+_ (coeffs-scale (g Fin.zero) (P Fin.zero) j)
      (row-combination (λ ρ → P (Fin.suc ρ)) (λ ρ → g (Fin.suc ρ)) j))

    supported-combine : ∀ {r′} (P : Fin r′ → SPoly k) g → (∀ ρ → Supported (P ρ)) → Supported (combine P g)
    supported-combine {zero} P g sp = []
    supported-combine {suc r′} P g sp = ++⁺ (map⁺′ (sp Fin.zero)) (supported-combine (λ ρ → P (Fin.suc ρ)) (λ ρ → g (Fin.suc ρ)) (λ ρ → sp (Fin.suc ρ)))
      where
      open import Data.List.Relation.Unary.All.Properties using (++⁺)
      map⁺′ : ∀ {q} → Supported q → Supported (scale (g Fin.zero) q)
      map⁺′ [] = []
      map⁺′ (i ∷ is) = i ∷ map⁺′ is

    -- Row-span vectors vanish at common zeros (all shifted rows in the box).
    row-mem-zero : (∀ ρ → Supported (shifted ρ)) → ∀ g v → (∀ j → v j ≡ rowComb g j) → ∀ x → CommonZero x → evalBox v x ≡ 0#
    row-mem-zero sp g v e x z = begin
      evalBox v x                         ≡⟨ sum-cong-≋ (λ j → cong (_* mono (col j) x) (trans (e j) (sym (row-combination shifted g j)))) ⟩
      evalBox (coeffs (combine shifted g)) x ≡⟨ eval-coeffs _ (supported-combine shifted g sp) x ⟩
      evalS (combine shifted g) x          ≡⟨ vanish g x z ⟩
      0#                                   ∎

    -- Consequence certificates: if g·M is the coefficient vector of a
    -- polynomial G supported in the box, then G = Σ_ρ g_ρ·x^(α_ρ)·F_(i_ρ)
    -- coefficientwise, and G vanishes at every common zero of the Fᵢ.
    consequence-identity : ∀ g G → (∀ j → rowComb g j ≡ coeffs G j) → ∀ j → coeffs (combine shifted g) j ≡ coeffs G j
    consequence-identity g G e j = trans (row-combination shifted g j) (e j)

    consequence : (∀ ρ → Supported (shifted ρ)) → ∀ g G → Supported G → (∀ j → rowComb g j ≡ coeffs G j) →
      ∀ x → CommonZero x → evalS G x ≡ 0#
    consequence sp g G spG e x z = trans (sym (eval-coeffs G spG x)) (row-mem-zero sp g (coeffs G) (λ j → sym (e j)) x z)

    -- A row combination equal to the constant 1 refutes every common zero.
    refutes : 1# ≢ 0# → (∀ ρ → Supported (shifted ρ)) → ∀ g → (j₁ : Fin N) → col j₁ ≡ Vec.replicate k 0 →
      (∀ j → rowComb g j ≡ (if does (j₁ ≟ᶠ j) then 1# else 0#)) → ∀ x → ¬ CommonZero x
    refutes 1≢0 sp g j₁ e₁ is-one x z = 1≢0 (trans (sym one) (row-mem-zero sp g _ (λ j → sym (is-one j)) x z))
      where
      mono-zero : ∀ {k′} (y : Vec A k′) → mono (Vec.replicate k′ 0) y ≡ 1#
      mono-zero [] = refl
      mono-zero (y ∷ ys) = trans (cong (1# *_) (mono-zero ys)) (CommutativeRing.*-identityˡ Ring 1#)
      one : evalBox (λ j → if does (j₁ ≟ᶠ j) then 1# else 0#) x ≡ 1#
      one = trans (sum-δ j₁ (λ j → mono (col j) x)) (trans (cong (λ γ → mono γ x) e₁) (mono-zero x))
