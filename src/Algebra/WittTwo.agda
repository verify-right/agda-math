{-# OPTIONS --safe --without-K #-}
-- Witt vectors of length two, through the ghost map.
--
-- For a prime p and any commutative ring, define on pairs
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − P_p(a₀, b₀)),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀b₀, a₀ᵖb₁ + b₀ᵖa₁ + p·a₁b₁),
-- with the carry polynomial P_p = ((x + y)ᵖ − xᵖ − yᵖ)/p of
-- `Algebra.SaitoCarry`. The ghost map w(a₀, a₁) = (a₀, a₀ᵖ + p·a₁) turns
-- both into coordinatewise operations:
--   w(a ⊕ b) = w(a) + w(b)                                   (`ghost-add`),
--   w(a ⊗ b) = w(a)·w(b)                                     (`ghost-mul`).
-- Over a ring without p-torsion the ghost map is injective, and the ring
-- laws of W₂ follow from those of the ghost ring; the identities above
-- hold in every commutative ring, because P_p has integer coefficients.
-- Both operations are commutative (`⊕-comm`, from the symmetry of P_p;
-- `⊗-comm`), (0, 0) is the zero (`⊕-identityʳ`, since P_p(x, 0) = 0) and
-- (1, 0) the unit (`⊗-identityˡ`).
-- Multiplying by p, the carry satisfies the cocycle identity
-- p·(P(a, b) + P(a + b, c)) = p·(P(b, c) + P(a, b + c)) (`cocycle-p`); in a
-- ring without p-torsion this gives the cocycle itself and associativity
-- of ⊕ (`TorsionFree.⊕-assoc`); the ghost map is then injective
-- (`ghost-injective`), which gives associativity of ⊗ and distributivity
-- (`⊗-assoc`, `⊗-distrib`). The identities without that hypothesis are
-- not formalized here.
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445
-- (ghost components, length-two formulas).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Algebra.WittTwo {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (prime : Prime (suc n)) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Mult semiring renaming (_×_ to _·_) using (×-assoc-*; ×-congʳ)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-distrib-*)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_)
open import Algebra.SaitoCarry R prime using (p; carry; expansion)

W₂ : Set c
W₂ = Carrier × Carrier

_⊕_ _⊗_ : W₂ → W₂ → W₂
(a₀ , a₁) ⊕ (b₀ , b₁) = a₀ + b₀ , a₁ + b₁ - carry a₀ b₀
(a₀ , a₁) ⊗ (b₀ , b₁) = a₀ * b₀ , a₀ ^ p * b₁ + b₀ ^ p * a₁ + p · (a₁ * b₁)

-- Second ghost component a₀ᵖ + p·a₁ (the first is a₀).
ghost : W₂ → Carrier
ghost (a₀ , a₁) = a₀ ^ p + p · a₁

private
  P̂ : Carrier
  P̂ = p · 1#

  -- p·z = P̂·z.
  scale : ∀ z → p · z ≈ P̂ * z
  scale z = trans (×-congʳ p (sym (*-identityˡ z))) (sym (×-assoc-* p 1# z))

ghost-add : ∀ a b → ghost (a ⊕ b) ≈ ghost a + ghost b
ghost-add (a₀ , a₁) (b₀ , b₁) = begin
  (a₀ + b₀) ^ p + p · (a₁ + b₁ - carry a₀ b₀)
    ≈⟨ +-cong (expansion a₀ b₀) (scale _) ⟩
  b₀ ^ p + (p · carry a₀ b₀ + a₀ ^ p) + P̂ * (a₁ + b₁ - carry a₀ b₀)
    ≈⟨ +-congʳ (+-congˡ (+-congʳ (scale _))) ⟩
  b₀ ^ p + (P̂ * carry a₀ b₀ + a₀ ^ p) + P̂ * (a₁ + b₁ - carry a₀ b₀)
    ≈⟨ solve 6 (λ y x c k u v → y :+ (k :* c :+ x) :+ k :* (u :+ v :- c) := (x :+ k :* u) :+ (y :+ k :* v))
         refl (b₀ ^ p) (a₀ ^ p) (carry a₀ b₀) P̂ a₁ b₁ ⟩
  (a₀ ^ p + P̂ * a₁) + (b₀ ^ p + P̂ * b₁)
    ≈⟨ sym (+-cong (+-congˡ (scale a₁)) (+-congˡ (scale b₁))) ⟩
  ghost (a₀ , a₁) + ghost (b₀ , b₁) ∎

ghost-mul : ∀ a b → ghost (a ⊗ b) ≈ ghost a * ghost b
ghost-mul (a₀ , a₁) (b₀ , b₁) = begin
  (a₀ * b₀) ^ p + p · (a₀ ^ p * b₁ + b₀ ^ p * a₁ + p · (a₁ * b₁))
    ≈⟨ +-cong (^-distrib-* a₀ b₀ p) (trans (scale _) (*-congˡ (+-congˡ (scale _)))) ⟩
  a₀ ^ p * b₀ ^ p + P̂ * (a₀ ^ p * b₁ + b₀ ^ p * a₁ + P̂ * (a₁ * b₁))
    ≈⟨ solve 5 (λ x y k u v → x :* y :+ k :* (x :* v :+ y :* u :+ k :* (u :* v)) := (x :+ k :* u) :* (y :+ k :* v))
         refl (a₀ ^ p) (b₀ ^ p) P̂ a₁ b₁ ⟩
  (a₀ ^ p + P̂ * a₁) * (b₀ ^ p + P̂ * b₁)
    ≈⟨ sym (*-cong (+-congˡ (scale a₁)) (+-congˡ (scale b₁))) ⟩
  ghost (a₀ , a₁) * ghost (b₀ , b₁) ∎

------------------------------------------------------------------------
-- Commutativity, and (0, 0) as the zero.

open import Algebra.SaitoCarry R prime using (symmetric)

⊕-comm : ∀ a b → proj₁ (a ⊕ b) ≈ proj₁ (b ⊕ a) × proj₂ (a ⊕ b) ≈ proj₂ (b ⊕ a)
⊕-comm (a₀ , a₁) (b₀ , b₁) = +-comm a₀ b₀ , +-cong (+-comm a₁ b₁) (-‿cong (symmetric a₀ b₀))

⊗-comm : ∀ a b → proj₁ (a ⊗ b) ≈ proj₁ (b ⊗ a) × proj₂ (a ⊗ b) ≈ proj₂ (b ⊗ a)
⊗-comm (a₀ , a₁) (b₀ , b₁) = *-comm a₀ b₀ , +-cong (+-comm _ _) (×-congʳ p (*-comm a₁ b₁))

open import Algebra.SaitoCarry R prime using (carry-zeroʳ)

⊕-identityʳ : ∀ a → proj₁ (a ⊕ (0# , 0#)) ≈ proj₁ a × proj₂ (a ⊕ (0# , 0#)) ≈ proj₂ a
⊕-identityʳ (a₀ , a₁) = +-identityʳ a₀ ,
  trans (+-cong (+-identityʳ a₁) (-‿cong (carry-zeroʳ a₀)))
    (trans (+-congˡ (sym (-0≈0))) (+-identityʳ a₁))
  where
  -0≈0 : 0# ≈ - 0#
  -0≈0 = sym (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))

-- (1, 0) is the unit of ⊗.
⊗-identityˡ : ∀ a → proj₁ ((1# , 0#) ⊗ a) ≈ proj₁ a × proj₂ ((1# , 0#) ⊗ a) ≈ proj₂ a
⊗-identityˡ (a₀ , a₁) = *-identityˡ a₀ , (begin
  1# ^ p * a₁ + a₀ ^ p * 0# + p · (0# * a₁)
    ≈⟨ +-cong (+-cong (*-congʳ (one-pow p)) (zeroʳ _)) (trans (scale _) (trans (*-congˡ (zeroˡ a₁)) (zeroʳ P̂))) ⟩
  1# * a₁ + 0# + 0#
    ≈⟨ trans (+-identityʳ _) (trans (+-identityʳ _) (*-identityˡ a₁)) ⟩
  a₁ ∎)
  where
  one-pow : ∀ k → 1# ^ k ≈ 1#
  one-pow ℕ.zero = refl
  one-pow (suc k) = trans (*-identityˡ _) (one-pow k)

------------------------------------------------------------------------
-- The carry cocycle, and associativity without p-torsion.

open import Algebra.SaitoCarry R prime using (carry-cong)

-- p·(P(a, b) + P(a + b, c)) = p·(P(b, c) + P(a, b + c)): both are
-- (a + b + c)ᵖ − aᵖ − bᵖ − cᵖ.
cocycle-p : ∀ a b c → p · (carry a b + carry (a + b) c) ≈ p · (carry b c + carry a (b + c))
cocycle-p a b c = begin
  p · (carry a b + carry (a + b) c)
    ≈⟨ trans (scale _) (distribˡ P̂ _ _) ⟩
  u + u′
    ≈⟨ solve 6 (λ x y z u u′ k → u :+ u′ := (z :+ (u′ :+ (y :+ (u :+ x)))) :- (x :+ y :+ z))
         refl (a ^ p) (b ^ p) (c ^ p) u u′ 0# ⟩
  (c ^ p + (u′ + (b ^ p + (u + a ^ p)))) - (a ^ p + b ^ p + c ^ p)
    ≈⟨ +-congʳ (trans (sym left) right) ⟩
  ((c ^ p + (v + b ^ p)) + (v′ + a ^ p)) - (a ^ p + b ^ p + c ^ p)
    ≈⟨ solve 6 (λ x y z v v′ k → (z :+ (v :+ y)) :+ (v′ :+ x) :- (x :+ y :+ z) := v :+ v′)
         refl (a ^ p) (b ^ p) (c ^ p) v v′ 0# ⟩
  v + v′
    ≈⟨ sym (trans (scale _) (distribˡ P̂ _ _)) ⟩
  p · (carry b c + carry a (b + c)) ∎
  where
  S = (a + b + c) ^ p
  u = P̂ * carry a b
  u′ = P̂ * carry (a + b) c
  v = P̂ * carry b c
  v′ = P̂ * carry a (b + c)
  -- S = c^p + (P̂·P(a+b, c) + (b^p + (P̂·P(a, b) + a^p)))
  left : S ≈ c ^ p + (P̂ * carry (a + b) c + (b ^ p + (P̂ * carry a b + a ^ p)))
  left = trans (expansion (a + b) c) (+-congˡ (+-cong (scale _) (trans (expansion a b) (+-congˡ (+-congʳ (scale _))))))
  -- S = (c^p + (P̂·P(b, c) + b^p)) + P̂·P(a, b + c) + a^p, via a + (b + c).
  right : S ≈ (c ^ p + (P̂ * carry b c + b ^ p)) + (P̂ * carry a (b + c) + a ^ p)
  right = trans (reflexive-pow (+-assoc a b c)) (trans (expansion a (b + c))
    (+-cong (trans (expansion b c) (+-congˡ (+-congʳ (scale _)))) (+-congʳ (scale _))))
    where
    reflexive-pow : ∀ {x y} → x ≈ y → x ^ p ≈ y ^ p
    reflexive-pow e = Algebra.Properties.Semiring.Exp.^-congˡ semiring p e
      where import Algebra.Properties.Semiring.Exp

module TorsionFree (torsion-free : ∀ x → p · x ≈ 0# → x ≈ 0#) where

  cocycle : ∀ a b c → carry a b + carry (a + b) c ≈ carry b c + carry a (b + c)
  cocycle a b c = cancel (torsion-free _ (begin
    p · (Lhs - Rhs)        ≈⟨ trans (scale _) (solve 3 (λ k l r → k :* (l :- r) := k :* l :- k :* r) refl P̂ Lhs Rhs) ⟩
    P̂ * Lhs - P̂ * Rhs      ≈⟨ +-cong (sym (scale Lhs)) (-‿cong (sym (scale Rhs))) ⟩
    p · Lhs - p · Rhs      ≈⟨ +-congʳ (cocycle-p a b c) ⟩
    p · Rhs - p · Rhs      ≈⟨ -‿inverseʳ _ ⟩
    0# ∎))
    where
    Lhs = carry a b + carry (a + b) c
    Rhs = carry b c + carry a (b + c)
    cancel : ∀ {x y} → x - y ≈ 0# → x ≈ y
    cancel {x} {y} e = trans (solve 2 (λ x y → x := (x :- y) :+ y) refl x y) (trans (+-congʳ e) (+-identityˡ y))

  ⊕-assoc : ∀ a b c → proj₁ ((a ⊕ b) ⊕ c) ≈ proj₁ (a ⊕ (b ⊕ c)) × proj₂ ((a ⊕ b) ⊕ c) ≈ proj₂ (a ⊕ (b ⊕ c))
  ⊕-assoc (a₀ , a₁) (b₀ , b₁) (c₀ , c₁) = +-assoc a₀ b₀ c₀ , (begin
    a₁ + b₁ - carry a₀ b₀ + c₁ - carry (a₀ + b₀) c₀
      ≈⟨ solve 5 (λ x y z u v → x :+ y :- u :+ z :- v := x :+ y :+ z :- (u :+ v)) refl a₁ b₁ c₁ (carry a₀ b₀) (carry (a₀ + b₀) c₀) ⟩
    a₁ + b₁ + c₁ - (carry a₀ b₀ + carry (a₀ + b₀) c₀)
      ≈⟨ +-congˡ (-‿cong (cocycle a₀ b₀ c₀)) ⟩
    a₁ + b₁ + c₁ - (carry b₀ c₀ + carry a₀ (b₀ + c₀))
      ≈⟨ solve 5 (λ x y z u v → x :+ y :+ z :- (u :+ v) := x :+ (y :+ z :- u) :- v) refl a₁ b₁ c₁ (carry b₀ c₀) (carry a₀ (b₀ + c₀)) ⟩
    a₁ + (b₁ + c₁ - carry b₀ c₀) - carry a₀ (b₀ + c₀) ∎)

  -- The ghost map is injective on pairs with equal first coordinate.
  ghost-injective : ∀ a b → proj₁ a ≈ proj₁ b → ghost a ≈ ghost b → proj₂ a ≈ proj₂ b
  ghost-injective (a₀ , a₁) (b₀ , b₁) e₀ e = cancel (torsion-free _ (begin
    p · (a₁ - b₁)         ≈⟨ trans (scale _) (solve 3 (λ k x y → k :* (x :- y) := k :* x :- k :* y) refl P̂ a₁ b₁) ⟩
    P̂ * a₁ - P̂ * b₁       ≈⟨ solve 4 (λ u v x y → u :- v := (x :+ u) :- (y :+ v) :+ (y :- x)) refl (P̂ * a₁) (P̂ * b₁) (a₀ ^ p) (b₀ ^ p) ⟩
    (a₀ ^ p + P̂ * a₁) - (b₀ ^ p + P̂ * b₁) + (b₀ ^ p - a₀ ^ p)
      ≈⟨ +-cong (+-cong (trans (+-congˡ (sym (scale a₁))) (trans e (+-congˡ (scale b₁)))) refl)
                (+-congʳ (Algebra.Properties.Semiring.Exp.^-congˡ semiring p (sym e₀))) ⟩
    (b₀ ^ p + P̂ * b₁) - (b₀ ^ p + P̂ * b₁) + (a₀ ^ p - a₀ ^ p)
      ≈⟨ trans (+-cong (-‿inverseʳ _) (-‿inverseʳ _)) (+-identityˡ 0#) ⟩
    0# ∎))
    where
    import Algebra.Properties.Semiring.Exp
    cancel : ∀ {x y} → x - y ≈ 0# → x ≈ y
    cancel {x} {y} e′ = trans (solve 2 (λ x y → x := (x :- y) :+ y) refl x y) (trans (+-congʳ e′) (+-identityˡ y))

  ⊗-assoc : ∀ a b c → proj₂ ((a ⊗ b) ⊗ c) ≈ proj₂ (a ⊗ (b ⊗ c))
  ⊗-assoc a b c = ghost-injective ((a ⊗ b) ⊗ c) (a ⊗ (b ⊗ c)) (*-assoc _ _ _)
    (trans (ghost-mul (a ⊗ b) c) (trans (*-congʳ (ghost-mul a b))
      (trans (*-assoc _ _ _) (sym (trans (ghost-mul a (b ⊗ c)) (*-congˡ (ghost-mul b c)))))))

  ⊗-distrib : ∀ a b c → proj₂ (a ⊗ (b ⊕ c)) ≈ proj₂ ((a ⊗ b) ⊕ (a ⊗ c))
  ⊗-distrib a b c = ghost-injective (a ⊗ (b ⊕ c)) ((a ⊗ b) ⊕ (a ⊗ c)) (distribˡ _ _ _)
    (trans (ghost-mul a (b ⊕ c)) (trans (*-congˡ (ghost-add b c))
      (trans (distribˡ _ _ _) (sym (trans (ghost-add (a ⊗ b) (a ⊗ c)) (+-cong (ghost-mul a b) (ghost-mul a c)))))))
