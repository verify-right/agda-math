{-# OPTIONS --safe --without-K #-}
-- Clearing coprime denominators in a commutative ring.
--
-- Let w₀, …, w_{k−1} be pairwise coprime: for i ≠ j there are s, t with
-- s·wᵢ + t·wⱼ = 1 (`Bezout`). If
--   Σᵢ uᵢ · Πⱼ≠ᵢ wⱼ = v · Πⱼ wⱼ                                  (`S`),
-- then wᵢ divides uᵢ for every i (`clear`). Equivalently
-- Σ uᵢ/wᵢ = v forces every uᵢ/wᵢ to be a ring element.
-- Proof: every term except the i-th contains wᵢ (`split`), so
-- uᵢ·Πⱼ≠ᵢ wⱼ ∈ (wᵢ); wᵢ is coprime to Πⱼ≠ᵢ wⱼ (`coprime-others`, from
-- `bezout-product`), so uᵢ = uᵢ(s wᵢ + t Πⱼ≠ᵢ wⱼ) ∈ (wᵢ).
-- Use (ePrint 2026/448): with wᵢ = (X − aᵢ)^mᵢ for distinct aᵢ over a field,
-- the batch-evaluation identity with multiplicities.
open import Algebra.Bundles using (CommutativeRing)
module Ring.DenominatorClearing {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; ∃)
open import Relation.Binary.PropositionalEquality as E using (_≢_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; :-_; _:=_)

Bezout : Carrier → Carrier → Set (c ⊔ ℓ)
Bezout a b = ∃ λ s → ∃ λ t → s * a + t * b ≈ 1#

Divides : Carrier → Carrier → Set (c ⊔ ℓ)
Divides a b = ∃ λ q → b ≈ a * q

-- a coprime to b and to b′ ⇒ a coprime to b·b′.
bezout-product : ∀ a b b′ → Bezout a b → Bezout a b′ → Bezout a (b * b′)
bezout-product a b b′ (s , t , e) (s′ , t′ , e′) =
  s * (s′ * a + t′ * b′) + t * b * s′ , t * t′ ,
  trans (identity s t s′ t′ a b b′) (trans (*-cong e e′) (*-identityˡ 1#))
  where
  identity : ∀ s t s′ t′ a b b′ →
    (s * (s′ * a + t′ * b′) + t * b * s′) * a + t * t′ * (b * b′) ≈ (s * a + t * b) * (s′ * a + t′ * b′)
  identity = solve 7 (λ s t s′ t′ a b b′ →
    (s :* (s′ :* a :+ t′ :* b′) :+ t :* b :* s′) :* a :+ t :* t′ :* (b :* b′)
      := (s :* a :+ t :* b) :* (s′ :* a :+ t′ :* b′)) refl

prod : ∀ {k} → (Fin k → Carrier) → Carrier
prod {zero} w = 1#
prod {suc k} w = w zero * prod (λ j → w (suc j))

-- Πⱼ≠ᵢ wⱼ.
others : ∀ {k} → (Fin k → Carrier) → Fin k → Carrier
others {suc k} w zero = prod (λ j → w (suc j))
others {suc k} w (suc i) = w zero * others (λ j → w (suc j)) i

-- Σᵢ uᵢ Πⱼ≠ᵢ wⱼ, with the common factor w₀ pulled out of the tail.
S : ∀ {k} → (Fin k → Carrier) → (Fin k → Carrier) → Carrier
S {zero} w u = 0#
S {suc k} w u = u zero * prod (λ j → w (suc j)) + w zero * S (λ j → w (suc j)) (λ j → u (suc j))

prod-split : ∀ {k} (w : Fin k → Carrier) i → prod w ≈ w i * others w i
prod-split {suc k} w zero = refl
prod-split {suc k} w (suc i) = begin
  w zero * prod w′                   ≈⟨ *-cong refl (prod-split w′ i) ⟩
  w zero * (w′ i * others w′ i)      ≈⟨ swap (w zero) (w′ i) (others w′ i) ⟩
  w′ i * (w zero * others w′ i) ∎
  where
  w′ = λ j → w (suc j)
  swap : ∀ x y z → x * (y * z) ≈ y * (x * z)
  swap = solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl

-- S = uᵢ Πⱼ≠ᵢ wⱼ + wᵢ·rest.
rest : ∀ {k} → (Fin k → Carrier) → (Fin k → Carrier) → Fin k → Carrier
rest {suc k} w u zero = S (λ j → w (suc j)) (λ j → u (suc j))
rest {suc k} w u (suc i) = u zero * others (λ j → w (suc j)) i + w zero * rest (λ j → w (suc j)) (λ j → u (suc j)) i

split : ∀ {k} (w u : Fin k → Carrier) i → S w u ≈ u i * others w i + w i * rest w u i
split {suc k} w u zero = refl
split {suc k} w u (suc i) = begin
  u zero * prod w′ + w zero * S w′ u′
    ≈⟨ +-cong (*-cong refl (prod-split w′ i)) (*-cong refl (split w′ u′ i)) ⟩
  u zero * (w′ i * o) + w zero * (u′ i * o + w′ i * r)
    ≈⟨ regroup (u zero) (w zero) (u′ i) (w′ i) o r ⟩
  u′ i * (w zero * o) + w′ i * (u zero * o + w zero * r) ∎
  where
  w′ = λ j → w (suc j)
  u′ = λ j → u (suc j)
  o = others w′ i
  r = rest w′ u′ i
  regroup : ∀ u0 w0 ui wi o r → u0 * (wi * o) + w0 * (ui * o + wi * r) ≈ ui * (w0 * o) + wi * (u0 * o + w0 * r)
  regroup = solve 6 (λ u0 w0 ui wi o r →
    u0 :* (wi :* o) :+ w0 :* (ui :* o :+ wi :* r) := ui :* (w0 :* o) :+ wi :* (u0 :* o :+ w0 :* r)) refl

Pairwise : ∀ {k} → (Fin k → Carrier) → Set (c ⊔ ℓ)
Pairwise w = ∀ i j → i ≢ j → Bezout (w i) (w j)

bezout-one : ∀ a → Bezout a 1#
bezout-one a = 0# , 1# , trans (+-cong (zeroˡ a) (*-identityˡ 1#)) (+-identityˡ 1#)

coprime-prod : ∀ {k} a (w : Fin k → Carrier) → (∀ j → Bezout a (w j)) → Bezout a (prod w)
coprime-prod {zero} a w h = bezout-one a
coprime-prod {suc k} a w h = bezout-product a _ _ (h zero) (coprime-prod a (λ j → w (suc j)) (λ j → h (suc j)))

coprime-others : ∀ {k} (w : Fin k → Carrier) → Pairwise w → ∀ i → Bezout (w i) (others w i)
coprime-others {suc k} w p zero = coprime-prod (w zero) _ (λ j → p zero (suc j) (λ ()))
coprime-others {suc k} w p (suc i) =
  bezout-product (w (suc i)) _ _ (p (suc i) zero (λ ()))
    (coprime-others (λ j → w (suc j)) (λ a b ne → p (suc a) (suc b) (λ e → ne (Data.Fin.Properties.suc-injective e))) i)
  where import Data.Fin.Properties

clear : ∀ {k} (w u : Fin k → Carrier) v → Pairwise w → S w u ≈ v * prod w → ∀ i → Divides (w i) (u i)
clear w u v p eq i with coprime-others w p i
... | s , t , bez = u i * s + t * (v * others w i - rest w u i) , (begin
  u i                                                    ≈⟨ sym (*-identityʳ (u i)) ⟩
  u i * 1#                                               ≈⟨ *-cong refl (sym bez) ⟩
  u i * (s * w i + t * others w i)                       ≈⟨ key (u i) s (w i) t (others w i) (rest w u i) v ⟩
  w i * (u i * s + t * (v * others w i - rest w u i)) + t * (u i * others w i + w i * rest w u i - v * (w i * others w i))
    ≈⟨ +-cong refl (*-cong refl (+-cong (sym (trans (split w u i) refl)) (-‿cong (*-cong refl (sym (prod-split w i)))))) ⟩
  w i * (u i * s + t * (v * others w i - rest w u i)) + t * (S w u - v * prod w)
    ≈⟨ +-cong refl (*-cong refl (trans (+-cong eq refl) (-‿inverseʳ _))) ⟩
  w i * (u i * s + t * (v * others w i - rest w u i)) + t * 0#
    ≈⟨ trans (+-cong refl (zeroʳ t)) (+-identityʳ _) ⟩
  w i * (u i * s + t * (v * others w i - rest w u i)) ∎)
  where
  key : ∀ ui s wi t o r v → ui * (s * wi + t * o) ≈
    wi * (ui * s + t * (v * o - r)) + t * (ui * o + wi * r - v * (wi * o))
  key = solve 7 (λ ui s wi t o r v → ui :* (s :* wi :+ t :* o) :=
    wi :* (ui :* s :+ t :* (v :* o :- r)) :+ t :* (ui :* o :+ wi :* r :- v :* (wi :* o))) refl

------------------------------------------------------------------------
-- Powers of distinct linear factors are coprime.

bezout-sym : ∀ a b → Bezout a b → Bezout b a
bezout-sym a b (s , t , e) = t , s , trans (+-comm _ _) e

power : Carrier → ℕ → Carrier
power x zero = 1#
power x (suc m) = x * power x m

bezout-powerʳ : ∀ a b m → Bezout a b → Bezout a (power b m)
bezout-powerʳ a b zero h = bezout-one a
bezout-powerʳ a b (suc m) h = bezout-product a b _ h (bezout-powerʳ a b m h)

bezout-powers : ∀ a b m m′ → Bezout a b → Bezout (power a m) (power b m′)
bezout-powers a b m m′ h =
  bezout-sym _ _ (bezout-powerʳ (power b m′) a m (bezout-sym _ _ (bezout-powerʳ a b m′ h)))

-- If d·(b − a) = 1 then d·(X − a) + (−d)·(X − b) = 1: X − a and X − b are
-- coprime in any ring containing X (e.g. R[X] with a, b constants).
linear : ∀ X a b d → d * (b - a) ≈ 1# → Bezout (X - a) (X - b)
linear X a b d inv = d , - d , trans (id X a b d) inv
  where
  id : ∀ X a b d → d * (X - a) + - d * (X - b) ≈ d * (b - a)
  id = solve 4 (λ X a b d → d :* (X :- a) :+ (:- d) :* (X :- b) := d :* (b :- a)) refl
