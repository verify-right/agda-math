------------------------------------------------------------------------
-- 2-typical Witt vectors of length two form a ring over every ring
--
-- For p = 2 the carry polynomial of Algebra.WittTwo is P₂(x, y) = x y,
-- so on pairs over any commutative ring R
--
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − a₀ b₀),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀ b₀, a₀² b₁ + b₀² a₁ + 2 a₁ b₁),
--   ⊖ (a₀, a₁)          = (−a₀, −a₁ − a₀²).
--
-- Every ring law is a polynomial identity with integer coefficients, so
-- it holds in every commutative ring (`witt-ring`); no 2-torsion-freeness
-- is needed, unlike the general-p argument of Algebra.WittTwo
-- (`TorsionFree`).  In characteristic 2, Frobenius (a₀², a₁²) is additive and
-- x ⊕ x = V(F x) (`CharTwo.F-⊕`, `CharTwo.double`).  The ghost map w(a₀, a₁) = (a₀, a₀² + 2a₁) is a ring
-- homomorphism to R × R (`ghost-⊕`, `ghost-⊗`).  The Teichmüller lift
-- [a] = (a, 0) is multiplicative (`teich-⊗`) and Verschiebung
-- V(a₀, a₁) = (0, a₀) is additive (`V-⊕`).  Over R = 𝔽₂ this is
-- ℤ/4: (a₀, a₁) ↦ a₀ + 2a₁ (Teichmüller digits).
--
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445,
-- §2–3 (Witt polynomials, length-two formulas).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Algebra.WittTwoTwo {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con; Polynomial)

infix 5 ⟨_,_⟩
record W : Set c where
  constructor ⟨_,_⟩
  field w₀ w₁ : Carrier
open W public

infix 4 _≋_
_≋_ : W → W → Set ℓ
x ≋ y = (w₀ x ≈ w₀ y) × (w₁ x ≈ w₁ y)

two : Carrier
two = 1# + 1#

infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ _⊗_ : W → W → W
⟨ a₀ , a₁ ⟩ ⊕ ⟨ b₀ , b₁ ⟩ = ⟨ a₀ + b₀ , a₁ + b₁ - a₀ * b₀ ⟩
⟨ a₀ , a₁ ⟩ ⊗ ⟨ b₀ , b₁ ⟩ = ⟨ a₀ * b₀ , a₀ * a₀ * b₁ + b₀ * b₀ * a₁ + two * (a₁ * b₁) ⟩

⊖_ : W → W
⊖ ⟨ a₀ , a₁ ⟩ = ⟨ - a₀ , - a₁ - a₀ * a₀ ⟩

zeroW oneW : W
zeroW = ⟨ 0# , 0# ⟩
oneW  = ⟨ 1# , 0# ⟩

ghost : W → Carrier × Carrier
ghost ⟨ a₀ , a₁ ⟩ = a₀ , a₀ * a₀ + two * a₁

private
  T : ∀ {n} → Polynomial n
  T {n} = con {n} (+ 1) :+ con (+ 1)
  ADD MUL : ∀ {n} → Polynomial n → Polynomial n → Polynomial n → Polynomial n → Polynomial n
  ADD a₀ a₁ b₀ b₁ = a₁ :+ b₁ :- a₀ :* b₀
  MUL a₀ a₁ b₀ b₁ = a₀ :* a₀ :* b₁ :+ b₀ :* b₀ :* a₁ :+ T :* (a₁ :* b₁)

ghost-⊕ : ∀ x y → proj₂ (ghost (x ⊕ y)) ≈ proj₂ (ghost x) + proj₂ (ghost y)
ghost-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = solve 4 (λ a₀ a₁ b₀ b₁ →
  (a₀ :+ b₀) :* (a₀ :+ b₀) :+ T :* (a₁ :+ b₁ :- a₀ :* b₀)
  := (a₀ :* a₀ :+ T :* a₁) :+ (b₀ :* b₀ :+ T :* b₁)) refl a₀ a₁ b₀ b₁

ghost-⊗ : ∀ x y → proj₂ (ghost (x ⊗ y)) ≈ proj₂ (ghost x) * proj₂ (ghost y)
ghost-⊗ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = solve 4 (λ a₀ a₁ b₀ b₁ →
  (a₀ :* b₀) :* (a₀ :* b₀) :+ T :* (a₀ :* a₀ :* b₁ :+ b₀ :* b₀ :* a₁ :+ T :* (a₁ :* b₁))
  := (a₀ :* a₀ :+ T :* a₁) :* (b₀ :* b₀ :+ T :* b₁)) refl a₀ a₁ b₀ b₁

open import Algebra.Structures _≋_ using (IsCommutativeRing)
import Relation.Binary.Structures as RS

private
  ≋-isEquivalence : RS.IsEquivalence _≋_
  ≋-isEquivalence = record
    { refl = refl , refl ; sym = λ (p , q) → sym p , sym q
    ; trans = λ (p , q) (p′ , q′) → trans p p′ , trans q q′ }

  ⊕-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊕ u) ≋ (y ⊕ v)
  ⊕-cong (p , q) (p′ , q′) = +-cong p p′ , +-cong (+-cong q q′) (-‿cong (*-cong p p′))

  ⊗-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊗ u) ≋ (y ⊗ v)
  ⊗-cong (p , q) (p′ , q′) = *-cong p p′ ,
    +-cong (+-cong (*-cong (*-cong p p) q′) (*-cong (*-cong p′ p′) q)) (*-cong refl (*-cong q q′))

  ⊖-cong : ∀ {x y} → x ≋ y → (⊖ x) ≋ (⊖ y)
  ⊖-cong (p , q) = -‿cong p , +-cong (-‿cong q) (-‿cong (*-cong p p))

witt-isCommutativeRing : IsCommutativeRing _⊕_ _⊗_ ⊖_ zeroW oneW
witt-isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = ≋-isEquivalence ; ∙-cong = ⊕-cong }
            ; assoc = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ →
                +-assoc a₀ b₀ c₀ ,
                solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
                  a₁ :+ b₁ :- a₀ :* b₀ :+ c₁ :- (a₀ :+ b₀) :* c₀
                  := a₁ :+ (b₁ :+ c₁ :- b₀ :* c₀) :- a₀ :* (b₀ :+ c₀)) refl a₀ a₁ b₀ b₁ c₀ c₁ } }
          ; identity = (λ { ⟨ a₀ , a₁ ⟩ → +-identityˡ a₀ ,
                          solve 2 (λ a₀ a₁ → con (+ 0) :+ a₁ :- con (+ 0) :* a₀ := a₁) refl a₀ a₁ })
                     , (λ { ⟨ a₀ , a₁ ⟩ → +-identityʳ a₀ ,
                          solve 2 (λ a₀ a₁ → a₁ :+ con (+ 0) :- a₀ :* con (+ 0) := a₁) refl a₀ a₁ }) }
        ; inverse = (λ { ⟨ a₀ , a₁ ⟩ → -‿inverseˡ a₀ ,
                       solve 2 (λ a₀ a₁ → (:- a₁ :- a₀ :* a₀) :+ a₁ :- (:- a₀) :* a₀ := con (+ 0)) refl a₀ a₁ })
                  , (λ { ⟨ a₀ , a₁ ⟩ → -‿inverseʳ a₀ ,
                       solve 2 (λ a₀ a₁ → a₁ :+ (:- a₁ :- a₀ :* a₀) :- a₀ :* (:- a₀) := con (+ 0)) refl a₀ a₁ })
        ; ⁻¹-cong = ⊖-cong }
      ; comm = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ → +-comm a₀ b₀ ,
          solve 4 (λ a₀ a₁ b₀ b₁ → a₁ :+ b₁ :- a₀ :* b₀ := b₁ :+ a₁ :- b₀ :* a₀) refl a₀ a₁ b₀ b₁ } }
    ; *-cong = ⊗-cong
    ; *-assoc = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ → *-assoc a₀ b₀ c₀ ,
        solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
          (a₀ :* b₀) :* (a₀ :* b₀) :* c₁ :+ c₀ :* c₀ :* (a₀ :* a₀ :* b₁ :+ b₀ :* b₀ :* a₁ :+ T :* (a₁ :* b₁))
            :+ T :* ((a₀ :* a₀ :* b₁ :+ b₀ :* b₀ :* a₁ :+ T :* (a₁ :* b₁)) :* c₁)
          := a₀ :* a₀ :* (b₀ :* b₀ :* c₁ :+ c₀ :* c₀ :* b₁ :+ T :* (b₁ :* c₁))
            :+ (b₀ :* c₀) :* (b₀ :* c₀) :* a₁
            :+ T :* (a₁ :* (b₀ :* b₀ :* c₁ :+ c₀ :* c₀ :* b₁ :+ T :* (b₁ :* c₁))))
          refl a₀ a₁ b₀ b₁ c₀ c₁ }
    ; *-identity = (λ { ⟨ a₀ , a₁ ⟩ → *-identityˡ a₀ ,
                      solve 2 (λ a₀ a₁ → con (+ 1) :* con (+ 1) :* a₁ :+ a₀ :* a₀ :* con (+ 0)
                                         :+ T :* (con (+ 0) :* a₁) := a₁) refl a₀ a₁ })
                 , (λ { ⟨ a₀ , a₁ ⟩ → *-identityʳ a₀ ,
                      solve 2 (λ a₀ a₁ → a₀ :* a₀ :* con (+ 0) :+ con (+ 1) :* con (+ 1) :* a₁
                                         :+ T :* (a₁ :* con (+ 0)) := a₁) refl a₀ a₁ })
    ; distrib = (λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ → distribˡ a₀ b₀ c₀ ,
        solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
          a₀ :* a₀ :* (b₁ :+ c₁ :- b₀ :* c₀) :+ (b₀ :+ c₀) :* (b₀ :+ c₀) :* a₁
            :+ T :* (a₁ :* (b₁ :+ c₁ :- b₀ :* c₀))
          := (a₀ :* a₀ :* b₁ :+ b₀ :* b₀ :* a₁ :+ T :* (a₁ :* b₁))
             :+ (a₀ :* a₀ :* c₁ :+ c₀ :* c₀ :* a₁ :+ T :* (a₁ :* c₁))
             :- (a₀ :* b₀) :* (a₀ :* c₀)) refl a₀ a₁ b₀ b₁ c₀ c₁ })
              , (λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ → distribʳ a₀ b₀ c₀ ,
        solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
          (b₀ :+ c₀) :* (b₀ :+ c₀) :* a₁ :+ a₀ :* a₀ :* (b₁ :+ c₁ :- b₀ :* c₀)
            :+ T :* ((b₁ :+ c₁ :- b₀ :* c₀) :* a₁)
          := (b₀ :* b₀ :* a₁ :+ a₀ :* a₀ :* b₁ :+ T :* (b₁ :* a₁))
             :+ (c₀ :* c₀ :* a₁ :+ a₀ :* a₀ :* c₁ :+ T :* (c₁ :* a₁))
             :- (b₀ :* a₀) :* (c₀ :* a₀)) refl a₀ a₁ b₀ b₁ c₀ c₁ }) }
  ; *-comm = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ → *-comm a₀ b₀ ,
      solve 4 (λ a₀ a₁ b₀ b₁ → a₀ :* a₀ :* b₁ :+ b₀ :* b₀ :* a₁ :+ T :* (a₁ :* b₁)
                             := b₀ :* b₀ :* a₁ :+ a₀ :* a₀ :* b₁ :+ T :* (b₁ :* a₁)) refl a₀ a₁ b₀ b₁ } }

witt-ring : CommutativeRing c ℓ
witt-ring = record { isCommutativeRing = witt-isCommutativeRing }

------------------------------------------------------------------------
-- Teichmüller lift and Verschiebung

teich : Carrier → W
teich a = ⟨ a , 0# ⟩

V : W → W
V ⟨ a₀ , _ ⟩ = ⟨ 0# , a₀ ⟩

-- [a][b] = [ab].
teich-⊗ : ∀ a b → (teich a ⊗ teich b) ≋ teich (a * b)
teich-⊗ a b = refl , solve 2 (λ a b → mul₁′ a b := con (+ 0)) refl a b
  where
  mul₁′ : ∀ {n} → Polynomial n → Polynomial n → Polynomial n
  mul₁′ a b = MUL a (con (+ 0)) b (con (+ 0))

-- V is additive.
V-⊕ : ∀ x y → V (x ⊕ y) ≋ (V x ⊕ V y)
V-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ =
  sym (+-identityˡ 0#) ,
  solve 2 (λ a₀ b₀ → a₀ :+ b₀ := ADD (con (+ 0)) a₀ (con (+ 0)) b₀) refl a₀ b₀

------------------------------------------------------------------------
-- Characteristic 2: Frobenius, and V F = 2

module CharTwo (two≈0 : two ≈ 0#) where

  F : W → W
  F ⟨ a₀ , a₁ ⟩ = ⟨ a₀ * a₀ , a₁ * a₁ ⟩

  private
    -- x + two·y ≈ x
    drop : ∀ x y → x + two * y ≈ x
    drop x y = trans (+-cong refl (trans (*-cong two≈0 refl) (zeroˡ y))) (+-identityʳ x)

    -- - x ≈ x (from 2x = 0)
    neg-self : ∀ x → - x ≈ x
    neg-self x = trans (sym (drop (- x) x))
      (solve 1 (λ x → :- x :+ T :* x := x) refl x)

  -- Frobenius is additive on W₂ over a ring of characteristic 2.
  F-⊕ : ∀ x y → F (x ⊕ y) ≋ (F x ⊕ F y)
  F-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ =
    trans (solve 2 (λ a b → (a :+ b) :* (a :+ b) := a :* a :+ b :* b :+ T :* (a :* b)) refl a₀ b₀)
          (drop _ (a₀ * b₀)) ,
    trans (solve 4 (λ a₀ a₁ b₀ b₁ →
              ADD a₀ a₁ b₀ b₁ :* ADD a₀ a₁ b₀ b₁
              := ADD (a₀ :* a₀) (a₁ :* a₁) (b₀ :* b₀) (b₁ :* b₁)
                 :+ T :* (a₁ :* b₁ :- a₁ :* (a₀ :* b₀) :- b₁ :* (a₀ :* b₀) :+ (a₀ :* a₀) :* (b₀ :* b₀)))
              refl a₀ a₁ b₀ b₁)
          (drop _ _)

  -- x ⊕ x = V (F x): doubling is Frobenius followed by Verschiebung.
  double : ∀ x → (x ⊕ x) ≋ V (F x)
  double ⟨ a₀ , a₁ ⟩ =
    trans (solve 1 (λ a → a :+ a := con (+ 0) :+ T :* a) refl a₀)
          (trans (drop 0# a₀) refl) ,
    trans (solve 2 (λ a₀ a₁ → ADD a₀ a₁ a₀ a₁ := :- (a₀ :* a₀) :+ T :* a₁) refl a₀ a₁)
          (trans (drop (- (a₀ * a₀)) a₁) (neg-self (a₀ * a₀)))
