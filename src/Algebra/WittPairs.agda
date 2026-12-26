{-# OPTIONS --safe --without-K #-}
-- Pairs with a carry form a commutative ring.
--
-- Let Φ and P be operations on a commutative ring R and π ∈ R with
--   Φ(a + b) = Φ(a) + Φ(b) + π·P(a, b),   Φ multiplicative,   Φ(1) = 1,
--   P symmetric,   P(0, a) = 0,   P(ca, cb) = Φ(c)·P(a, b)     (`IsCarry`),
--   P(a, b) + P(a + b, c) = P(b, c) + P(a, b + c)              (`Cocycle`).
-- Then
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − P(a₀, b₀)),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀ b₀, Φ(a₀) b₁ + Φ(b₀) a₁ + π a₁ b₁)
-- make R × R a commutative ring (`witt-ring`), and the ghost map
-- (a₀, a₁) ↦ (a₀, Φ(a₀) + π a₁) is a homomorphism to R × R (`ghost-⊕`,
-- `ghost-⊗`). The addition is the extension of R by R with cocycle −P;
-- associativity of ⊕ is the only law that uses `Cocycle`.
--
-- With Φ(a) = aᵖ, π = p and P(a, b) = ((a + b)ᵖ − aᵖ − bᵖ)/p these are the
-- p-typical Witt vectors of length two: Algebra.WittTwoTwo (P = ab) and
-- Algebra.WittTwoThree (P = a²b + ab²) over every ring, Algebra.WittTwo for
-- every prime p.
--
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445,
-- §2–3 (Witt polynomials, length-two formulas).
open import Algebra.Bundles using (CommutativeRing)

module Algebra.WittPairs {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (_⊔_)
open import Relation.Binary.Bundles using (Setoid)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

infix 5 ⟨_,_⟩
record W : Set c where
  constructor ⟨_,_⟩
  field w₀ w₁ : Carrier
open W public

infix 4 _≋_
_≋_ : W → W → Set ℓ
x ≋ y = (w₀ x ≈ w₀ y) × (w₁ x ≈ w₁ y)

record IsCarry (π : Carrier) (Φ : Carrier → Carrier) (P : Carrier → Carrier → Carrier) : Set (c ⊔ ℓ) where
  field
    Φ-cong    : ∀ {a b} → a ≈ b → Φ a ≈ Φ b
    Φ-*       : ∀ a b → Φ (a * b) ≈ Φ a * Φ b
    Φ-1       : Φ 1# ≈ 1#
    Φ-+       : ∀ a b → Φ (a + b) ≈ Φ a + Φ b + π * P a b
    P-cong    : ∀ {a b a′ b′} → a ≈ a′ → b ≈ b′ → P a b ≈ P a′ b′
    P-comm    : ∀ a b → P a b ≈ P b a
    P-zero    : ∀ a → P 0# a ≈ 0#
    P-scale   : ∀ c a b → P (c * a) (c * b) ≈ Φ c * P a b

Cocycle : (Carrier → Carrier → Carrier) → Set (c ⊔ ℓ)
Cocycle P = ∀ a b c → P a b + P (a + b) c ≈ P b c + P a (b + c)

≋-setoid : Setoid c ℓ
≋-setoid = record
  { Carrier = W ; _≈_ = _≋_
  ; isEquivalence = record
    { refl = refl , refl ; sym = λ (p , q) → sym p , sym q
    ; trans = λ (p , q) (p′ , q′) → trans p p′ , trans q q′ } }

module Operations {π Φ P} (isCarry : IsCarry π Φ P) where
  open IsCarry isCarry

  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ _⊗_ : W → W → W
  ⟨ a₀ , a₁ ⟩ ⊕ ⟨ b₀ , b₁ ⟩ = ⟨ a₀ + b₀ , a₁ + b₁ - P a₀ b₀ ⟩
  ⟨ a₀ , a₁ ⟩ ⊗ ⟨ b₀ , b₁ ⟩ = ⟨ a₀ * b₀ , Φ a₀ * b₁ + Φ b₀ * a₁ + π * (a₁ * b₁) ⟩

  ⊖_ : W → W
  ⊖ ⟨ a₀ , a₁ ⟩ = ⟨ - a₀ , - a₁ + P (- a₀) a₀ ⟩

  zeroW oneW : W
  zeroW = ⟨ 0# , 0# ⟩
  oneW  = ⟨ 1# , 0# ⟩

  ghost : W → Carrier × Carrier
  ghost ⟨ a₀ , a₁ ⟩ = a₀ , Φ a₀ + π * a₁

  ghost-⊕ : ∀ x y → proj₂ (ghost (x ⊕ y)) ≈ proj₂ (ghost x) + proj₂ (ghost y)
  ghost-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = trans (+-cong (Φ-+ a₀ b₀) refl)
    (solve 6 (λ Φa Φb t q a₁ b₁ → Φa :+ Φb :+ t :* q :+ t :* (a₁ :+ b₁ :- q) := Φa :+ t :* a₁ :+ (Φb :+ t :* b₁))
      refl (Φ a₀) (Φ b₀) π (P a₀ b₀) a₁ b₁)

  ghost-⊗ : ∀ x y → proj₂ (ghost (x ⊗ y)) ≈ proj₂ (ghost x) * proj₂ (ghost y)
  ghost-⊗ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = trans (+-cong (Φ-* a₀ b₀) refl)
    (solve 5 (λ Φa Φb t a₁ b₁ → Φa :* Φb :+ t :* (Φa :* b₁ :+ Φb :* a₁ :+ t :* (a₁ :* b₁))
                             := (Φa :+ t :* a₁) :* (Φb :+ t :* b₁)) refl (Φ a₀) (Φ b₀) π a₁ b₁)

  open import Algebra.Definitions _≋_

  ⊕-cong : Congruent₂ _⊕_
  ⊕-cong (p , q) (p′ , q′) = +-cong p p′ , +-cong (+-cong q q′) (-‿cong (P-cong p p′))

  ⊗-cong : Congruent₂ _⊗_
  ⊗-cong (p , q) (p′ , q′) = *-cong p p′ ,
    +-cong (+-cong (*-cong (Φ-cong p) q′) (*-cong (Φ-cong p′) q)) (*-cong refl (*-cong q q′))

  ⊖-cong : Congruent₁ ⊖_
  ⊖-cong (p , q) = -‿cong p , +-cong (-‿cong q) (P-cong (-‿cong p) p)

  ⊕-comm : Commutative _⊕_
  ⊕-comm ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = +-comm a₀ b₀ , +-cong (+-comm a₁ b₁) (-‿cong (P-comm a₀ b₀))

  ⊕-identityˡ : LeftIdentity zeroW _⊕_
  ⊕-identityˡ ⟨ a₀ , a₁ ⟩ = +-identityˡ a₀ , trans (+-cong refl (-‿cong (P-zero a₀)))
    (solve 1 (λ a → con (+ 0) :+ a :- con (+ 0) := a) refl a₁)

  ⊖-inverseˡ : LeftInverse zeroW ⊖_ _⊕_
  ⊖-inverseˡ ⟨ a₀ , a₁ ⟩ = -‿inverseˡ a₀ ,
    solve 2 (λ a p → :- a :+ p :+ a :- p := con (+ 0)) refl a₁ (P (- a₀) a₀)

  ⊗-comm : Commutative _⊗_
  ⊗-comm ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = *-comm a₀ b₀ , +-cong (+-comm _ _) (*-cong refl (*-comm a₁ b₁))

  ⊗-assoc : Associative _⊗_
  ⊗-assoc ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ = *-assoc a₀ b₀ c₀ ,
    trans (+-cong (+-cong (*-cong (Φ-* a₀ b₀) refl) refl) refl)
      (trans (solve 7 (λ Φa Φb Φc t a b c →
          Φa :* Φb :* c :+ Φc :* (Φa :* b :+ Φb :* a :+ t :* (a :* b)) :+ t :* ((Φa :* b :+ Φb :* a :+ t :* (a :* b)) :* c)
          := Φa :* (Φb :* c :+ Φc :* b :+ t :* (b :* c)) :+ Φb :* Φc :* a :+ t :* (a :* (Φb :* c :+ Φc :* b :+ t :* (b :* c))))
          refl (Φ a₀) (Φ b₀) (Φ c₀) π a₁ b₁ c₁)
        (+-cong (+-cong refl (*-cong (sym (Φ-* b₀ c₀)) refl)) refl))

  ⊗-identityˡ : LeftIdentity oneW _⊗_
  ⊗-identityˡ ⟨ a₀ , a₁ ⟩ = *-identityˡ a₀ , trans (+-cong (+-cong (*-cong Φ-1 refl) refl) refl)
    (solve 3 (λ Φa t a → con (+ 1) :* a :+ Φa :* con (+ 0) :+ t :* (con (+ 0) :* a) := a) refl (Φ a₀) π a₁)

  ⊗-distribˡ-⊕ : _⊗_ DistributesOverˡ _⊕_
  ⊗-distribˡ-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ = distribˡ a₀ b₀ c₀ ,
    trans (+-cong (+-cong refl (*-cong (Φ-+ b₀ c₀) refl)) refl)
      (trans (solve 8 (λ Φa Φb Φc t q a b c →
          Φa :* (b :+ c :- q) :+ (Φb :+ Φc :+ t :* q) :* a :+ t :* (a :* (b :+ c :- q))
          := (Φa :* b :+ Φb :* a :+ t :* (a :* b)) :+ (Φa :* c :+ Φc :* a :+ t :* (a :* c)) :- Φa :* q)
          refl (Φ a₀) (Φ b₀) (Φ c₀) π (P b₀ c₀) a₁ b₁ c₁)
        (+-cong refl (-‿cong (sym (P-scale a₀ b₀ c₀)))))

  -- Teichmüller lift and Verschiebung.
  teich : Carrier → W
  teich a = ⟨ a , 0# ⟩

  V : W → W
  V ⟨ a₀ , _ ⟩ = ⟨ 0# , a₀ ⟩

  -- [a][b] = [ab].
  teich-⊗ : ∀ a b → (teich a ⊗ teich b) ≋ teich (a * b)
  teich-⊗ a b = refl , solve 3 (λ Φa Φb t →
    Φa :* con (+ 0) :+ Φb :* con (+ 0) :+ t :* (con (+ 0) :* con (+ 0)) := con (+ 0)) refl (Φ a) (Φ b) π

  -- V is additive.
  V-⊕ : ∀ x y → V (x ⊕ y) ≋ (V x ⊕ V y)
  V-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ = sym (+-identityˡ 0#) ,
    sym (trans (+-cong refl (-‿cong (P-zero 0#))) (solve 1 (λ s → s :- con (+ 0) := s) refl (a₀ + b₀)))

module Ring {π Φ P} (isCarry : IsCarry π Φ P) (cocycle : Cocycle P) where
  open Operations isCarry public
  open import Algebra.Definitions _≋_ using (Associative)
  open import Algebra.Structures _≋_ using (IsCommutativeRing)
  open import Algebra.Consequences.Setoid ≋-setoid

  ⊕-assoc : Associative _⊕_
  ⊕-assoc ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ ⟨ c₀ , c₁ ⟩ = +-assoc a₀ b₀ c₀ ,
    trans (solve 5 (λ a b c p q → a :+ b :- p :+ c :- q := a :+ b :+ c :- (p :+ q)) refl a₁ b₁ c₁ _ _)
      (trans (+-cong refl (-‿cong (cocycle a₀ b₀ c₀)))
        (solve 5 (λ a b c p q → a :+ b :+ c :- (p :+ q) := a :+ (b :+ c :- p) :- q) refl a₁ b₁ c₁ _ _))

  witt-isCommutativeRing : IsCommutativeRing _⊕_ _⊗_ ⊖_ zeroW oneW
  witt-isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = Setoid.isEquivalence ≋-setoid ; ∙-cong = ⊕-cong }
              ; assoc = ⊕-assoc }
            ; identity = comm∧idˡ⇒id ⊕-comm ⊕-identityˡ }
          ; inverse = comm∧invˡ⇒inv ⊕-comm ⊖-inverseˡ
          ; ⁻¹-cong = ⊖-cong }
        ; comm = ⊕-comm }
      ; *-cong = ⊗-cong
      ; *-assoc = ⊗-assoc
      ; *-identity = comm∧idˡ⇒id ⊗-comm ⊗-identityˡ
      ; distrib = comm∧distrˡ⇒distr ⊕-cong ⊗-comm ⊗-distribˡ-⊕ }
    ; *-comm = ⊗-comm }

  witt-ring : CommutativeRing c ℓ
  witt-ring = record { isCommutativeRing = witt-isCommutativeRing }
