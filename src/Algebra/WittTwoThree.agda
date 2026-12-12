------------------------------------------------------------------------
-- 3-typical Witt vectors of length two form a ring over every ring
--
-- For p = 3 the carry is P₃(x, y) = ((x + y)³ − x³ − y³)/3 = x²y + xy²:
--
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − (a₀²b₀ + a₀b₀²)),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀ b₀, a₀³ b₁ + b₀³ a₁ + 3 a₁ b₁),
--   ⊖ (a₀, a₁)          = (−a₀, −a₁)    (P₃(a, −a) = 0).
--
-- As for p = 2 (Algebra.WittTwoTwo) every ring law is an integer
-- polynomial identity, so W₂ is a commutative ring over every R
-- (`witt-ring`), and the ghost map (a₀, a₀³ + 3a₁) is a ring
-- homomorphism; the Teichmüller lift [a] = (a, 0) is multiplicative
-- (`teich-⊗`) and Verschiebung V(a₀, a₁) = (0, a₀) is additive (`V-⊕`).
-- The ghost map is a ring.  Over 𝔽₃ this is ℤ/9.
--
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Algebra.WittTwoThree {c ℓ} (R : CommutativeRing c ℓ) where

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

three : Carrier
three = 1# + 1# + 1#

infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ _⊗_ : W → W → W
⟨ a₀ , a₁ ⟩ ⊕ ⟨ b₀ , b₁ ⟩ = ⟨ a₀ + b₀ , a₁ + b₁ - (a₀ * a₀ * b₀ + a₀ * b₀ * b₀) ⟩
⟨ a₀ , a₁ ⟩ ⊗ ⟨ b₀ , b₁ ⟩ = ⟨ a₀ * b₀ , a₀ * a₀ * a₀ * b₁ + b₀ * b₀ * b₀ * a₁ + three * (a₁ * b₁) ⟩

⊖_ : W → W
⊖ ⟨ a₀ , a₁ ⟩ = ⟨ - a₀ , - a₁ ⟩

zeroW oneW : W
zeroW = ⟨ 0# , 0# ⟩
oneW  = ⟨ 1# , 0# ⟩

ghost : W → Carrier × Carrier
ghost ⟨ a₀ , a₁ ⟩ = a₀ , a₀ * a₀ * a₀ + three * a₁

private
  T : ∀ {n} → Polynomial n
  T {n} = con {n} (+ 1) :+ con (+ 1) :+ con (+ 1)

private
  P : ∀ {n} → Polynomial n → Polynomial n → Polynomial n
  P {n} x y = x :* x :* y :+ x :* y :* y
  -- solver expressions for the operations
  add₁ : ∀ {n} → Polynomial n → Polynomial n → Polynomial n → Polynomial n → Polynomial n
  add₁ {n} a₀ a₁ b₀ b₁ = a₁ :+ b₁ :- P {n} a₀ b₀
  mul₁ : ∀ {n} → Polynomial n → Polynomial n → Polynomial n → Polynomial n → Polynomial n
  mul₁ {n} a₀ a₁ b₀ b₁ = a₀ :* a₀ :* a₀ :* b₁ :+ b₀ :* b₀ :* b₀ :* a₁ :+ T {n} :* (a₁ :* b₁)
  ADD MUL : ∀ {n} → Polynomial n → Polynomial n → Polynomial n → Polynomial n → Polynomial n
  ADD = add₁
  MUL = mul₁

ghost-⊕ : ∀ x y → proj₂ (ghost (x ⊕ y)) ≈ proj₂ (ghost x) + proj₂ (ghost y)
ghost-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = solve 4 (λ a₀ a₁ b₀ b₁ →
  (a₀ :+ b₀) :* (a₀ :+ b₀) :* (a₀ :+ b₀) :+ T :* add₁ a₀ a₁ b₀ b₁
  := (a₀ :* a₀ :* a₀ :+ T :* a₁) :+ (b₀ :* b₀ :* b₀ :+ T :* b₁)) refl a₀ a₁ b₀ b₁

ghost-⊗ : ∀ x y → proj₂ (ghost (x ⊗ y)) ≈ proj₂ (ghost x) * proj₂ (ghost y)
ghost-⊗ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = solve 4 (λ a₀ a₁ b₀ b₁ →
  (a₀ :* b₀) :* (a₀ :* b₀) :* (a₀ :* b₀) :+ T :* mul₁ a₀ a₁ b₀ b₁
  := (a₀ :* a₀ :* a₀ :+ T :* a₁) :* (b₀ :* b₀ :* b₀ :+ T :* b₁)) refl a₀ a₁ b₀ b₁

open import Algebra.Structures _≋_ using (IsCommutativeRing)
import Relation.Binary.Structures as RS

private
  ≋-isEquivalence : RS.IsEquivalence _≋_
  ≋-isEquivalence = record
    { refl = refl , refl ; sym = λ (p , q) → sym p , sym q
    ; trans = λ (p , q) (p′ , q′) → trans p p′ , trans q q′ }

  ⊕-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊕ u) ≋ (y ⊕ v)
  ⊕-cong (p , q) (p′ , q′) = +-cong p p′ ,
    +-cong (+-cong q q′) (-‿cong (+-cong (*-cong (*-cong p p) p′) (*-cong (*-cong p p′) p′)))

  ⊗-cong : ∀ {x y u v} → x ≋ y → u ≋ v → (x ⊗ u) ≋ (y ⊗ v)
  ⊗-cong (p , q) (p′ , q′) = *-cong p p′ ,
    +-cong (+-cong (*-cong (*-cong (*-cong p p) p) q′) (*-cong (*-cong (*-cong p′ p′) p′) q))
           (*-cong refl (*-cong q q′))

  ⊖-cong : ∀ {x y} → x ≋ y → (⊖ x) ≋ (⊖ y)
  ⊖-cong (p , q) = -‿cong p , -‿cong q

witt-isCommutativeRing : IsCommutativeRing _⊕_ _⊗_ ⊖_ zeroW oneW
witt-isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = ≋-isEquivalence ; ∙-cong = ⊕-cong }
            ; assoc = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ → +-assoc a₀ b₀ c₀ ,
                solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
                  add₁ (a₀ :+ b₀) (add₁ a₀ a₁ b₀ b₁) c₀ c₁
                  := add₁ a₀ a₁ (b₀ :+ c₀) (add₁ b₀ b₁ c₀ c₁)) refl a₀ a₁ b₀ b₁ c₀ c₁ } }
          ; identity = (λ { ⟨ a₀ , a₁ ⟩ → +-identityˡ a₀ ,
                          solve 2 (λ a₀ a₁ → add₁ (con (+ 0)) (con (+ 0)) a₀ a₁ := a₁) refl a₀ a₁ })
                     , (λ { ⟨ a₀ , a₁ ⟩ → +-identityʳ a₀ ,
                          solve 2 (λ a₀ a₁ → add₁ a₀ a₁ (con (+ 0)) (con (+ 0)) := a₁) refl a₀ a₁ }) }
        ; inverse = (λ { ⟨ a₀ , a₁ ⟩ → -‿inverseˡ a₀ ,
                       solve 2 (λ a₀ a₁ → add₁ (:- a₀) (:- a₁) a₀ a₁ := con (+ 0)) refl a₀ a₁ })
                  , (λ { ⟨ a₀ , a₁ ⟩ → -‿inverseʳ a₀ ,
                       solve 2 (λ a₀ a₁ → add₁ a₀ a₁ (:- a₀) (:- a₁) := con (+ 0)) refl a₀ a₁ })
        ; ⁻¹-cong = ⊖-cong }
      ; comm = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ → +-comm a₀ b₀ ,
          solve 4 (λ a₀ a₁ b₀ b₁ → add₁ a₀ a₁ b₀ b₁ := add₁ b₀ b₁ a₀ a₁) refl a₀ a₁ b₀ b₁ } }
    ; *-cong = ⊗-cong
    ; *-assoc = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ → *-assoc a₀ b₀ c₀ ,
        solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
          mul₁ (a₀ :* b₀) (mul₁ a₀ a₁ b₀ b₁) c₀ c₁
          := mul₁ a₀ a₁ (b₀ :* c₀) (mul₁ b₀ b₁ c₀ c₁)) refl a₀ a₁ b₀ b₁ c₀ c₁ }
    ; *-identity = (λ { ⟨ a₀ , a₁ ⟩ → *-identityˡ a₀ ,
                      solve 2 (λ a₀ a₁ → mul₁ (con (+ 1)) (con (+ 0)) a₀ a₁ := a₁) refl a₀ a₁ })
                 , (λ { ⟨ a₀ , a₁ ⟩ → *-identityʳ a₀ ,
                      solve 2 (λ a₀ a₁ → mul₁ a₀ a₁ (con (+ 1)) (con (+ 0)) := a₁) refl a₀ a₁ })
    ; distrib = (λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ → distribˡ a₀ b₀ c₀ ,
        solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
          mul₁ a₀ a₁ (b₀ :+ c₀) (add₁ b₀ b₁ c₀ c₁)
          := add₁ (a₀ :* b₀) (mul₁ a₀ a₁ b₀ b₁) (a₀ :* c₀) (mul₁ a₀ a₁ c₀ c₁)) refl a₀ a₁ b₀ b₁ c₀ c₁ })
              , (λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ → distribʳ a₀ b₀ c₀ ,
        solve 6 (λ a₀ a₁ b₀ b₁ c₀ c₁ →
          mul₁ (b₀ :+ c₀) (add₁ b₀ b₁ c₀ c₁) a₀ a₁
          := add₁ (b₀ :* a₀) (mul₁ b₀ b₁ a₀ a₁) (c₀ :* a₀) (mul₁ c₀ c₁ a₀ a₁)) refl a₀ a₁ b₀ b₁ c₀ c₁ }) }
  ; *-comm = λ { ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ → *-comm a₀ b₀ ,
      solve 4 (λ a₀ a₁ b₀ b₁ → mul₁ a₀ a₁ b₀ b₁ := mul₁ b₀ b₁ a₀ a₁) refl a₀ a₁ b₀ b₁ } }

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
