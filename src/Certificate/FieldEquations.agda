{-# OPTIONS --safe --without-K #-}
-- Coefficients of term lists and reduction by the field equations.
--
-- `coeffS p γ` is the coefficient of x^γ in the term list p, and p ≈ r
-- means equal coefficients (`_≈_`), i.e. equality as polynomials.
-- The field equation for variable j is Eⱼ = Xⱼ^Q − Xⱼ (`fieldEq`), for any
-- Q ≥ 1 (for 𝔽_q take Q = q). A quotient witness is a list of triples
-- (b, α, j) standing for Σ b·x^α·Eⱼ (`quotient`).
-- Reduction (`Field.Reduction.reduce`, for Q ≥ 2): every term list p has a
-- reduced form r with all exponents < Q (`Reduced`) and an explicit
-- witness W such that
--   p ≃ r ++ quotient W                                    (`Result.equiv`),
-- where p ≃ p′ means equal coefficients and equal values at every point
-- (`_≃_`); the evaluation half saves re-deriving values from coefficients.
-- One step uses x^e = x^(e−Q+1) + x^(e−Q)·(x^Q − x) for e ≥ Q: as term
-- lists, (c, γ) ≈ (c, γ′) ++ c·x^α·Eⱼ, because the right-hand side is
-- (c, γ′) + (c, γ) − (c, γ′). Variables are reduced from the first to the
-- last; the exponent e of the current variable decreases by Q − 1 per step.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed.,
--   Cambridge University Press, 1997, Chapter 7, §1 (reduced polynomials
--   modulo Xⱼ^q − Xⱼ).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Certificate.FieldEquations {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Certificate.Degree
open import Data.Fin.Properties using () renaming (_≟_ to _≟ᶠ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Vec.Base as Vec using (Vec; []; _∷_; replicate)
open import Data.Vec.Properties using (≡-dec; ∷-injective)
open import Data.Vec.Relation.Unary.All as VAll using () renaming (All to VAll; [] to v[]; _∷_ to _v∷_)
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All as LAll using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (if_then_else_)
import Data.Bool.Base
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as P
open import Certificate.Macaulay isRing using (Ring; Exp; _+ᵉ_; mono; mono-+; SPoly; evalS; shift; scale; eval-shift; eval-scale; eval-++)
open CommutativeRing Ring using (_+_; _*_; -_; 0#; 1#; +-identityʳ; +-identityˡ; zeroʳ; zeroˡ; *-identityˡ; *-identityʳ)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open P.≡-Reasoning

------------------------------------------------------------------------
-- Coefficients

_≟ᵉ_ : ∀ {k} (α γ : Exp k) → Dec (α ≡ γ)
_≟ᵉ_ = ≡-dec ℕP._≟_

[_≟_]_ : ∀ {k} → Exp k → Exp k → A → A
[ δ ≟ γ ] c = if does (δ ≟ᵉ γ) then c else 0#

coeffS : ∀ {k} → SPoly k → Exp k → A
coeffS [] γ = 0#
coeffS ((c , δ) ∷ p) γ = [ δ ≟ γ ] c + coeffS p γ

infix 4 _≈_
record _≈_ {k} (p r : SPoly k) : Set where
  constructor coeffs
  field at : ∀ γ → coeffS p γ ≡ coeffS r γ
open _≈_ public

≈-refl : ∀ {k} {p : SPoly k} → p ≈ p
≈-refl = coeffs λ γ → refl

≈-sym : ∀ {k} {p r : SPoly k} → p ≈ r → r ≈ p
≈-sym e = coeffs λ γ → sym (at e γ)

≈-trans : ∀ {k} {p r s : SPoly k} → p ≈ r → r ≈ s → p ≈ s
≈-trans e f = coeffs λ γ → trans (at e γ) (at f γ)

coeff-++ : ∀ {k} (p r : SPoly k) γ → coeffS (p ++ r) γ ≡ coeffS p γ + coeffS r γ
coeff-++ [] r γ = sym (+-identityˡ _)
coeff-++ ((c , δ) ∷ p) r γ = trans (cong (_+_ ([ δ ≟ γ ] c)) (coeff-++ p r γ))
  (solve 3 (λ a b e → a :+ (b :+ e) := (a :+ b) :+ e) refl ([ δ ≟ γ ] c) (coeffS p γ) (coeffS r γ))

private
  if-scale : ∀ b g c → (if b then g * c else 0#) ≡ g * (if b then c else 0#)
  if-scale Data.Bool.Base.true g c = refl
  if-scale Data.Bool.Base.false g c = sym (zeroʳ g)

coeff-scale : ∀ {k} g (p : SPoly k) γ → coeffS (scale g p) γ ≡ g * coeffS p γ
coeff-scale g [] γ = sym (zeroʳ g)
coeff-scale g ((c , δ) ∷ p) γ = trans (cong₂ _+_ (if-scale (does (δ ≟ᵉ γ)) g c) (coeff-scale g p γ))
  (solve 3 (λ g a e → g :* a :+ g :* e := g :* (a :+ e)) refl g ([ δ ≟ γ ] c) (coeffS p γ))

++-cong : ∀ {k} {p p′ r r′ : SPoly k} → p ≈ p′ → r ≈ r′ → (p ++ r) ≈ (p′ ++ r′)
++-cong {p = p} {p′} {r} {r′} e f = coeffs λ γ → trans (coeff-++ p r γ) (trans (cong₂ _+_ (at e γ) (at f γ)) (sym (coeff-++ p′ r′ γ)))

------------------------------------------------------------------------
-- Field equations and quotient witnesses

module Field (Q : ℕ) where

  -- Exponent m at variable j, 0 elsewhere.
  single : ∀ {k} → Fin k → ℕ → Exp k
  single {suc k} F.zero m = m ∷ replicate k 0
  single (F.suc j) m = 0 ∷ single j m

  -- Eⱼ = Xⱼ^Q − Xⱼ.
  fieldEq : ∀ {k} → Fin k → SPoly k
  fieldEq j = (1# , single j Q) ∷ (- 1# , single j 1) ∷ []

  Witness : ℕ → Set
  Witness k = List (A × Exp k × Fin k)

  quotient : ∀ {k} → Witness k → SPoly k
  quotient [] = []
  quotient ((b , α , j) ∷ W) = scale b (shift α (fieldEq j)) ++ quotient W

  quotient-++ : ∀ {k} (W W′ : Witness k) → quotient (W List.++ W′) ≡ quotient W ++ quotient W′
  quotient-++ [] W′ = refl
  quotient-++ ((b , α , j) ∷ W) W′ = trans (cong (scale b (shift α (fieldEq j)) ++_) (quotient-++ W W′))
    (sym (Data.List.Properties.++-assoc (scale b (shift α (fieldEq j))) (quotient W) (quotient W′)))
    where import Data.List.Properties

  quotient-eval : ∀ {k} (W : Witness k) x → evalS (quotient W) x ≡ List.foldr (λ (t : A × Exp k × Fin k) s → proj₁ t * (mono (proj₁ (proj₂ t)) x * evalS (fieldEq (proj₂ (proj₂ t))) x) + s) 0# W
  quotient-eval [] x = refl
  quotient-eval ((b , α , j) ∷ W) x = trans (eval-++ (scale b (shift α (fieldEq j))) (quotient W) x)
    (cong₂ _+_ (trans (eval-scale b (shift α (fieldEq j)) x) (cong (b *_) (eval-shift α (fieldEq j) x))) (quotient-eval W x))

  -- If every field equation vanishes at x, so does every quotient.
  quotient-zero : ∀ {k} (W : Witness k) x → (∀ j → evalS (fieldEq j) x ≡ 0#) → evalS (quotient W) x ≡ 0#
  quotient-zero [] x z = refl
  quotient-zero ((b , α , j) ∷ W) x z = trans (eval-++ (scale b (shift α (fieldEq j))) (quotient W) x)
    (trans (cong₂ _+_ (trans (eval-scale b (shift α (fieldEq j)) x) (trans (cong (b *_) (trans (eval-shift α (fieldEq j) x) (trans (cong (mono α x *_) (z j)) (zeroʳ _)))) (zeroʳ b))) (quotient-zero W x z))
      (+-identityʳ 0#))

  ----------------------------------------------------------------------
  -- Exponent arithmetic

  private
    +ᵉ-zero : ∀ {k} (γ : Exp k) → γ +ᵉ replicate k 0 ≡ γ
    +ᵉ-zero [] = refl
    +ᵉ-zero (e ∷ γ) = cong₂ _∷_ (ℕP.+-identityʳ e) (+ᵉ-zero γ)

  -- Set exponent j to n.
  set : ∀ {k} → Fin k → Exp k → ℕ → Exp k
  set F.zero (e ∷ γ) n = n ∷ γ
  set (F.suc j) (e ∷ γ) n = e ∷ set j γ n

  get : ∀ {k} → Fin k → Exp k → ℕ
  get = λ j γ → Vec.lookup γ j

  set-single : ∀ {k} (j : Fin k) γ n m → set j γ n +ᵉ single j m ≡ set j γ (n ℕ.+ m)
  set-single F.zero (e ∷ γ) n m = cong ((n ℕ.+ m) ∷_) (+ᵉ-zero γ)
  set-single (F.suc j) (e ∷ γ) n m = cong₂ _∷_ (ℕP.+-identityʳ e) (set-single j γ n m)

  set-get : ∀ {k} (j : Fin k) γ → set j γ (get j γ) ≡ γ
  set-get F.zero (e ∷ γ) = refl
  set-get (F.suc j) (e ∷ γ) = cong (e ∷_) (set-get j γ)

  get-set : ∀ {k} (j : Fin k) γ n → get j (set j γ n) ≡ n
  get-set F.zero (e ∷ γ) n = refl
  get-set (F.suc j) (e ∷ γ) n = get-set j γ n

  get-set-other : ∀ {k} (i j : Fin k) γ n → i P.≢ j → get i (set j γ n) ≡ get i γ
  get-set-other F.zero F.zero (e ∷ γ) n ne = Data.Empty.⊥-elim (ne refl)
    where import Data.Empty
  get-set-other F.zero (F.suc j) (e ∷ γ) n ne = refl
  get-set-other (F.suc i) F.zero (e ∷ γ) n ne = refl
  get-set-other (F.suc i) (F.suc j) (e ∷ γ) n ne = get-set-other i j γ n (λ e′ → ne (cong F.suc e′))

  ----------------------------------------------------------------------
  -- One reduction step: (c, γ) ≈ (c, γ′) ++ c·x^α·Eⱼ when γⱼ = Q + r.

  module Step {k} (c : A) (γ : Exp k) (j : Fin k) (r : ℕ) (e : get j γ ≡ r ℕ.+ Q) where
    α γ′ : Exp k
    α = set j γ r
    γ′ = set j γ (r ℕ.+ 1)

    top : α +ᵉ single j Q ≡ γ
    top = trans (set-single j γ r Q) (trans (cong (set j γ) (sym e)) (set-get j γ))
    low : α +ᵉ single j 1 ≡ γ′
    low = set-single j γ r 1

    private
      rhs : SPoly k
      rhs = (c , γ′) ∷ scale c (shift α (fieldEq j))

    private
      -- The three terms of rhs, by definition of scale and shift.
      cases : ∀ (b b′ : Data.Bool.Base.Bool) →
        (if b then c else 0#) + 0# ≡ (if b′ then c else 0#) + ((if b then c * 1# else 0#) + ((if b′ then c * - 1# else 0#) + 0#))
      cases Data.Bool.Base.true Data.Bool.Base.true = solve 1 (λ c → c :+ con (+ 0) := c :+ (c :* con (+ 1) :+ (c :* (:- con (+ 1)) :+ con (+ 0)))) refl c
      cases Data.Bool.Base.true Data.Bool.Base.false = solve 1 (λ c → c :+ con (+ 0) := con (+ 0) :+ (c :* con (+ 1) :+ (con (+ 0) :+ con (+ 0)))) refl c
      cases Data.Bool.Base.false Data.Bool.Base.true = solve 1 (λ c → con (+ 0) :+ con (+ 0) := c :+ (con (+ 0) :+ (c :* (:- con (+ 1)) :+ con (+ 0)))) refl c
      cases Data.Bool.Base.false Data.Bool.Base.false = solve 0 (con (+ 0) :+ con (+ 0) := con (+ 0) :+ (con (+ 0) :+ (con (+ 0) :+ con (+ 0)))) refl

    step-≈ : ((c , γ) ∷ []) ≈ rhs
    step-≈ = coeffs λ δ → trans (cases (does (γ ≟ᵉ δ)) (does (γ′ ≟ᵉ δ)))
      (cong₂ (λ u v → [ γ′ ≟ δ ] c + ((if does (u ≟ᵉ δ) then c * 1# else 0#) + ((if does (v ≟ᵉ δ) then c * - 1# else 0#) + 0#))) (sym top) (sym low))

    step-eval : ∀ x → evalS ((c , γ) ∷ []) x ≡ evalS rhs x
    step-eval x = trans (solve 3 (λ c m m′ → c :* m :+ con (+ 0) := c :* m′ :+ (c :* con (+ 1) :* m :+ (c :* (:- con (+ 1)) :* m′ :+ con (+ 0)))) refl c (mono γ x) (mono γ′ x))
      (cong₂ (λ u v → c * mono γ′ x + ((c * 1#) * mono u x + ((c * - 1#) * mono v x + 0#))) (sym top) (sym low))

  ----------------------------------------------------------------------
  -- Equal coefficients and equal values at every point, together.

  infix 4 _≃_
  _≃_ : ∀ {k} → SPoly k → SPoly k → Set
  p ≃ r = p ≈ r × (∀ x → evalS p x ≡ evalS r x)

  ≃-refl : ∀ {k} {p : SPoly k} → p ≃ p
  ≃-refl = ≈-refl , λ x → refl

  ≃-trans : ∀ {k} {p r s : SPoly k} → p ≃ r → r ≃ s → p ≃ s
  ≃-trans (e , f) (e′ , f′) = ≈-trans e e′ , λ x → trans (f x) (f′ x)

  ≃-++ : ∀ {k} {p p′ r r′ : SPoly k} → p ≃ p′ → r ≃ r′ → (p ++ r) ≃ (p′ ++ r′)
  ≃-++ {p = p} {p′} {r} {r′} (e , f) (e′ , f′) = ++-cong e e′ ,
    λ x → trans (eval-++ p r x) (trans (cong₂ _+_ (f x) (f′ x)) (sym (eval-++ p′ r′ x)))

  ≃-≡ : ∀ {k} {p r : SPoly k} → p ≡ r → p ≃ r
  ≃-≡ refl = ≃-refl

  ≃-comm : ∀ {k} (p r : SPoly k) → (p ++ r) ≃ (r ++ p)
  ≃-comm p r = coeffs (λ γ → trans (coeff-++ p r γ) (trans (CommutativeRing.+-comm Ring _ _) (sym (coeff-++ r p γ)))) ,
    λ x → trans (eval-++ p r x) (trans (CommutativeRing.+-comm Ring _ _) (sym (eval-++ r p x)))

  ≃-assoc : ∀ {k} (p r s : SPoly k) → ((p ++ r) ++ s) ≃ (p ++ (r ++ s))
  ≃-assoc p r s = ≃-≡ (Data.List.Properties.++-assoc p r s)
    where import Data.List.Properties

  ≃-identityʳ : ∀ {k} (p : SPoly k) → (p ++ []) ≃ p
  ≃-identityʳ p = ≃-≡ (Data.List.Properties.++-identityʳ p)
    where import Data.List.Properties

  ----------------------------------------------------------------------
  -- Reducing one variable of one term

  Reduced : ∀ {k} → SPoly k → Set
  Reduced p = All (λ t → VAll (_< Q) (proj₂ t)) p

  module Reduction (2≤Q : 2 ≤ Q) where

    -- One reduction step stays within any bound d of the term.
    step-within : ∀ {k} {d : Deg k} c (γ : Exp k) j r (e : get j γ ≡ r ℕ.+ Q) → γ ≼ d →
      (set j γ (r ℕ.+ 1) ≼ d) × Within d (scale c (shift (set j γ r) (fieldEq j)))
    step-within {d = d} c γ j r e h = γ′≼ , (subst (_≼ d) (sym S.top) h ∷ subst (_≼ d) (sym S.low) γ′≼ ∷ [])
      where
      module S = Step c γ j r e
      r+1≤ : r ℕ.+ 1 ≤ get j γ
      r+1≤ = subst (r ℕ.+ 1 ≤_) (sym e) (ℕP.+-monoʳ-≤ r (ℕP.≤-trans (s≤s z≤n) 2≤Q))
      γ′≼ : set j γ (r ℕ.+ 1) ≼ d
      γ′≼ i with i ≟ᶠ j
      ... | yes refl = subst (_≤ d j) (sym (get-set j γ (r ℕ.+ 1))) (ℕP.≤-trans r+1≤ (h j))
      ... | no ne = subst (_≤ d i) (sym (get-set-other i j γ (r ℕ.+ 1) ne)) (h i)

    record VarResult {k} (c : A) (γ : Exp k) (j : Fin k) : Set where
      field
        exponent : Exp k
        witness : Witness k
        equiv : ((c , γ) ∷ []) ≃ (((c , exponent) ∷ []) ++ quotient witness)
        below : get j exponent < Q
        others : ∀ i → i P.≢ j → get i exponent ≡ get i γ
        exponent-within : ∀ d → γ ≼ d → exponent ≼ d
        rows-within : ∀ d → γ ≼ d → Within d (quotient witness)

    reduceVar : ∀ {k} (fuel : ℕ) c (γ : Exp k) j → get j γ ≤ fuel → VarResult c γ j
    reduceVar fuel c γ j bound with get j γ ℕP.<? Q
    ... | yes lt = record { exponent = γ ; witness = [] ; equiv = ≃-sym-id ; below = lt ; others = λ i _ → refl ; exponent-within = λ d h → h ; rows-within = λ d h → [] }
      where
      ≃-sym-id : ((c , γ) ∷ []) ≃ (((c , γ) ∷ []) ++ quotient [])
      ≃-sym-id = ≃-≡ (sym (Data.List.Properties.++-identityʳ ((c , γ) ∷ [])))
        where import Data.List.Properties
    reduceVar zero c γ j bound | no ge = Data.Empty.⊥-elim (ge (subst (_< Q) (sym (ℕP.n≤0⇒n≡0 bound)) (ℕP.≤-trans (s≤s z≤n) 2≤Q)))
      where import Data.Empty
    reduceVar (suc fuel) c γ j bound | no ge = record
      { exponent = VarResult.exponent next
      ; witness = (c , S.α , j) ∷ VarResult.witness next
      ; equiv = chain
      ; below = VarResult.below next
      ; others = λ i ne → trans (VarResult.others next i ne) (get-set-other i j γ (r ℕ.+ 1) ne)
      ; exponent-within = λ d h → VarResult.exponent-within next d (proj₁ (step-within c γ j r e h))
      ; rows-within = λ d h → within-++ (proj₂ (step-within c γ j r e h)) (VarResult.rows-within next d (proj₁ (step-within c γ j r e h)))
      }
      where
      r = get j γ ∸ Q
      e : get j γ ≡ r ℕ.+ Q
      e = sym (ℕP.m∸n+n≡m (ℕP.≮⇒≥ ge))
      module S = Step c γ j r e
      -- the new exponent r + 1 ≤ fuel since r + Q = get j γ ≤ fuel + 1 and Q ≥ 2
      bound′ : get j S.γ′ ≤ fuel
      bound′ = subst (_≤ fuel) (sym (get-set j γ (r ℕ.+ 1)))
        (ℕP.≤-pred (subst (_≤ suc fuel) (ℕP.+-suc r 1) (ℕP.≤-trans (ℕP.+-monoʳ-≤ r 2≤Q) (ℕP.≤-trans (ℕP.≤-reflexive (sym e)) bound))))
      next = reduceVar fuel c S.γ′ j bound′
      S′ = scale c (shift S.α (fieldEq j))
      chain : ((c , γ) ∷ []) ≃ (((c , VarResult.exponent next) ∷ []) ++ quotient ((c , S.α , j) ∷ VarResult.witness next))
      chain = ≃-trans (S.step-≈ , S.step-eval)
        (≃-trans (≃-++ (VarResult.equiv next) (≃-refl {p = S′}))
        (≃-trans (≃-assoc ((c , VarResult.exponent next) ∷ []) (quotient (VarResult.witness next)) S′)
        (≃-++ (≃-refl {p = (c , VarResult.exponent next) ∷ []}) (≃-comm (quotient (VarResult.witness next)) S′))))

    ----------------------------------------------------------------------
    -- Reducing every variable of one term

    private
      open import Data.List.Membership.Propositional using (_∈_)
      open import Data.List.Membership.Propositional.Properties using (∈-allFin)
      open import Data.List.Relation.Unary.Any using (here; there)
      import Data.Fin.Properties

      -- (p ++ q) ++ (r ++ s) ≃ (p ++ r) ++ (q ++ s)
      ≃-middle : ∀ {k} (p q r s : SPoly k) → ((p ++ q) ++ (r ++ s)) ≃ ((p ++ r) ++ (q ++ s))
      ≃-middle p q r s =
        ≃-trans (≃-assoc p q (r ++ s))
        (≃-trans (≃-++ (≃-refl {p = p}) (≃-trans (≃-≡ (sym (Data.List.Properties.++-assoc q r s))) (≃-trans (≃-++ (≃-comm q r) (≃-refl {p = s})) (≃-assoc r q s))))
        (≃-≡ (sym (Data.List.Properties.++-assoc p r (q ++ s)))))
        where import Data.List.Properties

    record TermResult {k} (c : A) (γ : Exp k) (js : List (Fin k)) : Set where
      field
        exponent : Exp k
        witness : Witness k
        equiv : ((c , γ) ∷ []) ≃ (((c , exponent) ∷ []) ++ quotient witness)
        below : ∀ i → i ∈ js → get i exponent < Q
        others : ∀ i → ¬ i ∈ js → get i exponent ≡ get i γ
        exponent-within : ∀ d → γ ≼ d → exponent ≼ d
        rows-within : ∀ d → γ ≼ d → Within d (quotient witness)

    reduceVars : ∀ {k} c (γ : Exp k) js → TermResult c γ js
    reduceVars c γ [] = record { exponent = γ ; witness = [] ; equiv = ≃-≡ (sym (Data.List.Properties.++-identityʳ ((c , γ) ∷ [])))
                               ; below = λ i () ; others = λ i _ → refl ; exponent-within = λ d h → h ; rows-within = λ d h → [] }
      where import Data.List.Properties
    reduceVars {k} c γ (j ∷ js) = record
      { exponent = TermResult.exponent rest
      ; witness = VarResult.witness v List.++ TermResult.witness rest
      ; equiv = chain
      ; below = below′
      ; others = λ i ni → trans (TermResult.others rest i (λ m → ni (there m))) (VarResult.others v i (λ e → ni (here e)))
      ; exponent-within = λ d h → TermResult.exponent-within rest d (VarResult.exponent-within v d h)
      ; rows-within = λ d h → subst (Within d) (sym (quotient-++ (VarResult.witness v) (TermResult.witness rest)))
          (within-++ (VarResult.rows-within v d h) (TermResult.rows-within rest d (VarResult.exponent-within v d h)))
      }
      where
      v = reduceVar (get j γ) c γ j ℕP.≤-refl
      rest = reduceVars c (VarResult.exponent v) js
      ρ = TermResult.exponent rest
      chain : ((c , γ) ∷ []) ≃ (((c , ρ) ∷ []) ++ quotient (VarResult.witness v List.++ TermResult.witness rest))
      chain = ≃-trans (VarResult.equiv v)
        (≃-trans (≃-++ (TermResult.equiv rest) (≃-refl {p = quotient (VarResult.witness v)}))
        (≃-trans (≃-assoc ((c , ρ) ∷ []) (quotient (TermResult.witness rest)) (quotient (VarResult.witness v)))
        (≃-++ (≃-refl {p = (c , ρ) ∷ []})
          (≃-trans (≃-comm (quotient (TermResult.witness rest)) (quotient (VarResult.witness v)))
                   (≃-≡ (sym (quotient-++ (VarResult.witness v) (TermResult.witness rest))))))))
      open import Data.List.Membership.DecPropositional (Data.Fin.Properties._≟_ {k}) using (_∈?_)
      below′ : ∀ i → i ∈ (j ∷ js) → get i ρ < Q
      below′ i m with i ∈? js
      ... | yes m′ = TermResult.below rest i m′
      ... | no nm with m
      ...   | here refl = subst (_< Q) (sym (TermResult.others rest i nm)) (VarResult.below v)
      ...   | there m′ = Data.Empty.⊥-elim (nm m′)
        where import Data.Empty

    private
      all-lookup : ∀ {k} (ρ : Exp k) → (∀ i → get i ρ < Q) → VAll (_< Q) ρ
      all-lookup [] h = v[]
      all-lookup (e ∷ ρ) h = h F.zero v∷ all-lookup ρ (λ i → h (F.suc i))

    ----------------------------------------------------------------------
    -- Reducing a term list

    record Result {k} (p : SPoly k) : Set where
      field
        reduced : SPoly k
        witness : Witness k
        equiv : p ≃ (reduced ++ quotient witness)
        is-reduced : Reduced reduced
        reduced-within : ∀ d → Within d p → Within d reduced
        rows-within : ∀ d → Within d p → Within d (quotient witness)

    reduce : ∀ {k} (p : SPoly k) → Result p
    reduce [] = record { reduced = [] ; witness = [] ; equiv = ≃-refl ; is-reduced = [] ; reduced-within = λ d h → [] ; rows-within = λ d h → [] }
    reduce {k} ((c , γ) ∷ p) = record
      { reduced = (c , TermResult.exponent t) ∷ Result.reduced rest
      ; witness = TermResult.witness t List.++ Result.witness rest
      ; equiv = ≃-trans (≃-++ {p = (c , γ) ∷ []} (TermResult.equiv t) (Result.equiv rest))
          (≃-trans (≃-middle ((c , TermResult.exponent t) ∷ []) (quotient (TermResult.witness t)) (Result.reduced rest) (quotient (Result.witness rest)))
            (≃-++ (≃-refl {p = (c , TermResult.exponent t) ∷ Result.reduced rest}) (≃-≡ (sym (quotient-++ (TermResult.witness t) (Result.witness rest))))))
      ; is-reduced = all-lookup (TermResult.exponent t) (λ i → TermResult.below t i (∈-allFin i)) ∷ Result.is-reduced rest
      ; reduced-within = λ { d (h ∷ hp) → TermResult.exponent-within t d h ∷ Result.reduced-within rest d hp }
      ; rows-within = λ { d (h ∷ hp) → subst (Within d) (sym (quotient-++ (TermResult.witness t) (Result.witness rest)))
          (within-++ (TermResult.rows-within t d h) (Result.rows-within rest d hp)) }
      }
      where
      t = reduceVars c γ (List.allFin k)
      rest = reduce p
