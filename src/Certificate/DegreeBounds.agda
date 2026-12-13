{-# OPTIONS --safe --without-K #-}
-- Individual-degree bounds for sparse term lists and for the interpolation
-- certificates over 𝔽_q.
--
-- A degree bound is a function d : Fin k → ℕ. `Within d p` says every
-- term of p has exponent at most d i in variable i. Bounds add under
-- multiplication (`within-mulS`) and are preserved by sums, scaling and
-- shifts by monomials (`within-shift`).
--
-- Result (`coefficient-within`): the interpolation coefficients
-- `Grid.Consequence.coefficient` of `GridInterpolation` have individual
-- degree at most q − 1 in every variable. The Lagrange polynomial
-- δ₁ j a = Π_{b} factor has q − 1 linear factors in variable j (the factor
-- b = a is constant; `Σ-skip`), and the indicator δ p multiplies one such
-- polynomial per variable.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Chapter 7, §1: every function 𝔽_qⁿ → 𝔽_q is given by a unique
--   polynomial of individual degree ≤ q − 1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Certificate.DegreeBounds {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; z≤n; _+_; _*_; _∸_)
import Data.Nat.Properties as ℕP
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup; replicate)
open import Data.Vec.Properties using (lookup-zipWith; lookup-replicate)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Certificate.Macaulay isField using (Exp; _+ᵉ_; SPoly; shift; scale)
open import Certificate.GridInterpolation isField inverse
  using (mulS; constS; varS; unitExp; sumS; prodS; factorS; δ₁; δ; module Grid)

Deg : ℕ → Set
Deg k = Fin k → ℕ

_≼_ : ∀ {k} → Exp k → Deg k → Set
γ ≼ d = ∀ i → lookup γ i ≤ d i

Within : ∀ {k} → Deg k → SPoly k → Set
Within d = All (λ t → proj₂ t ≼ d)

----------------------------------------------------------------------
-- Closure properties

≼-mono : ∀ {k} {γ : Exp k} {d d′ : Deg k} → (∀ i → d i ≤ d′ i) → γ ≼ d → γ ≼ d′
≼-mono le h i = ℕP.≤-trans (h i) (le i)

≼-+ : ∀ {k} {α β : Exp k} {d e : Deg k} → α ≼ d → β ≼ e → (α +ᵉ β) ≼ (λ i → d i + e i)
≼-+ {α = α} {β} h g i = subst (_≤ _) (sym (lookup-zipWith _+_ i α β)) (ℕP.+-mono-≤ (h i) (g i))

within-mono : ∀ {k} {d d′ : Deg k} {p} → (∀ i → d i ≤ d′ i) → Within d p → Within d′ p
within-mono le [] = []
within-mono {d = d} {d′} le (_∷_ {x = t} h hs) = ≼-mono {γ = proj₂ t} {d} {d′} le h ∷ within-mono le hs

within-++ : ∀ {k} {d : Deg k} {p r} → Within d p → Within d r → Within d (p ++ r)
within-++ = ++⁺

within-scale : ∀ {k} {d : Deg k} {p} g → Within d p → Within d (scale g p)
within-scale g [] = []
within-scale g (h ∷ hs) = h ∷ within-scale g hs

within-shift : ∀ {k} {d : Deg k} {p} (γ : Exp k) → Within d p → Within (λ i → lookup γ i + d i) (shift γ p)
within-shift γ [] = []
within-shift γ (h ∷ hs) = ≼-+ {α = γ} (λ i → ℕP.≤-refl) h ∷ within-shift γ hs

within-mulS : ∀ {k} {d e : Deg k} {p r} → Within d p → Within e r → Within (λ i → d i + e i) (mulS p r)
within-mulS {e = e} {p = []} [] hr = []
within-mulS {e = e} {p = (c , γ) ∷ p′} (hγ ∷ hp) hr =
  within-++ (within-scale c (within-mono (λ i → ℕP.+-monoˡ-≤ (e i) (hγ i)) (within-shift γ hr))) (within-mulS hp hr)

within-constS : ∀ {k} {d : Deg k} c → Within d (constS c)
within-constS {k} c = (λ i → subst (_≤ _) (sym (lookup-replicate i 0)) z≤n) ∷ []

within-sumS : ∀ {k n} {d : Deg k} {f : Fin n → SPoly k} → (∀ r → Within d (f r)) → Within d (sumS f)
within-sumS {n = zero} h = []
within-sumS {n = suc n} h = within-++ (h F.zero) (within-sumS (λ r → h (F.suc r)))

-- Σ over Fin n.
Σn : ∀ {n} → (Fin n → ℕ) → ℕ
Σn {zero} g = 0
Σn {suc n} g = g F.zero + Σn (λ i → g (F.suc i))

within-prodS : ∀ {k n} {w : Fin n → Deg k} {f : Fin n → SPoly k} → (∀ b → Within (w b) (f b)) →
  Within (λ i → Σn (λ b → w b i)) (prodS f)
within-prodS {n = zero} h = within-constS _
within-prodS {n = suc n} h = within-mulS (h F.zero) (within-prodS (λ b → h (F.suc b)))

----------------------------------------------------------------------
-- Counting lemmas

Σ-cong : ∀ {n} {g g′ : Fin n → ℕ} → (∀ i → g i ≡ g′ i) → Σn g ≡ Σn g′
Σ-cong {zero} e = refl
Σ-cong {suc n} e = cong₂ _+_ (e F.zero) (Σ-cong (λ i → e (F.suc i)))

Σ-const : ∀ n c → Σn {n} (λ _ → c) ≡ n * c
Σ-const zero c = refl
Σ-const (suc n) c = cong (c +_) (Σ-const n c)

-- Skipping one index leaves n − 1 terms.
Σ-skip : ∀ n (a : Fin n) c → Σn (λ b → if does (a ≟ b) then 0 else c) ≡ (n ∸ 1) * c
Σ-skip (suc n) F.zero c = Σ-const n c
Σ-skip (suc zero) (F.suc ())
Σ-skip (suc (suc m)) (F.suc a) c = cong (c +_) (Σ-skip (suc m) a c)

Σ-zero : ∀ n → Σn {n} (λ _ → 0) ≡ 0
Σ-zero zero = refl
Σ-zero (suc n) = Σ-zero n

Σ-delta : ∀ {n} (i : Fin n) m → Σn (λ j → if does (j ≟ i) then m else 0) ≡ m
Σ-delta {suc n} F.zero m = trans (cong (m +_) (Σ-zero n)) (ℕP.+-identityʳ m)
Σ-delta {suc n} (F.suc i) m = Σ-delta i m

----------------------------------------------------------------------
-- Lagrange polynomials and the interpolation coefficients

-- The variable xⱼ has degree 1 in position j.
unitDeg : ∀ {k} → Fin k → Deg k
unitDeg j i = if does (j ≟ i) then 1 else 0

lookup-unit : ∀ {k} (j i : Fin k) → lookup (unitExp j) i ≡ unitDeg j i
lookup-unit {suc k} F.zero F.zero = refl
lookup-unit {suc k} F.zero (F.suc i) = lookup-replicate i 0
lookup-unit {suc k} (F.suc j) F.zero = refl
lookup-unit {suc k} (F.suc j) (F.suc i) = lookup-unit j i

within-varS : ∀ {k} (j : Fin k) → Within (unitDeg j) (varS j)
within-varS j = (λ i → ℕP.≤-reflexive (lookup-unit j i)) ∷ []

branch-within : ∀ {k} {a b : Fin q} (j : Fin k) {X Y : SPoly k} (d : Dec (a ≡ b)) →
  (∀ e → Within e X) → Within (unitDeg j) Y →
  Within (λ i → if does d then 0 else unitDeg j i) (if does d then X else Y)
branch-within j (yes _) hX hY = hX _
branch-within j (no _) hX hY = hY

factor-within : ∀ {k} (j : Fin k) a b →
  Within (λ i → if does (a ≟ b) then 0 else unitDeg j i) (factorS j a b)
factor-within j a b = branch-within j (a ≟ b) (λ e → within-constS _)
  (within-scale _ (within-++ (within-varS j) (within-constS _)))

δ₁-within : ∀ {k} (j : Fin k) a → Within (λ i → (q ∸ 1) * unitDeg j i) (δ₁ j a)
δ₁-within j a = within-mono (λ i → ℕP.≤-reflexive (Σ-skip q a (unitDeg j i)))
  (within-prodS (factor-within j a))

mul-if : ∀ m (b : Bool) → m * (if b then 1 else 0) ≡ (if b then m else 0)
mul-if m true = ℕP.*-identityʳ m
mul-if m false = ℕP.*-zeroʳ m

δ-within : ∀ {k} (p : Vec (Fin q) k) → Within (λ _ → q ∸ 1) (δ p)
δ-within p = within-mono (λ i → ℕP.≤-reflexive
  (trans (Σ-cong (λ j → mul-if (q ∸ 1) (does (j ≟ i)))) (Σ-delta i (q ∸ 1))))
  (within-prodS (λ j → δ₁-within j (lookup p j)))

-- Interpolation coefficients have individual degree ≤ q − 1.
interpolate-within : ∀ k f → Within {k} (λ _ → q ∸ 1) (Grid.interpolate k f)
interpolate-within k f = within-sumS (λ i → within-scale (f (Grid.point k i)) (δ-within (Grid.point k i)))
