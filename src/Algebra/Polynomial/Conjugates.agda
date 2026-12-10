{-# OPTIONS --safe --without-K #-}
-- Orbit polynomials of a ring endomorphism have fixed coefficients.
--
-- φ is a ring endomorphism of A. Applying φ to coefficients is a ring
-- endomorphism of A[X] (`map-+`, `map-*`). For α with φ^k(α) = α, the
-- orbit polynomial
--   m(Y) = (Y − α)(Y − φα)⋯(Y − φ^(k−1)α)                    (`orbit-poly`)
-- satisfies φ(m) = m (`fixed-poly`): φ maps the factors to the same
-- factors in rotated order. Hence every coefficient c of m satisfies
-- φ(c) = c (`fixed-coefficients`). With φ the Frobenius x ↦ x^p of
-- F[X]/(f) over 𝔽_p, the fixed elements form the prime field, so m has
-- coefficients in 𝔽_p and vanishes at α: the conjugates of α give a
-- polynomial over the base field (the minimal polynomial when the orbit
-- is the full Frobenius orbit).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter V, §5 (conjugates under the Frobenius automorphism).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Conjugates {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (φ : A → A)
  (φ-+ : ∀ a b → φ (a ⊕ b) ≡ φ a ⊕ φ b)
  (φ-* : ∀ a b → φ (a ⊗ b) ≡ φ a ⊗ φ b)
  (φ-1 : φ 𝟙 ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityʳ; zeroʳ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base as List using (List; []; _∷_; _∷ʳ_; map)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
import Ring.IntegerSolver polyRing as S
open S using (_:=_; _:*_)

private
  -- φ(0) = 0 and φ(−a) = −φ(a), from additivity.
  φ-0 : φ 0# ≡ 0#
  φ-0 = cancel (trans (sym (φ-+ 0# 0#)) (trans (cong φ (CommutativeRing.+-identityˡ Ring 0#)) (sym (CommutativeRing.+-identityˡ Ring (φ 0#)))))
    where
    cancel : ∀ {x} → x + x ≡ 0# + x → x ≡ 0#
    cancel {x} e = trans (sym (CommutativeRing.+-identityʳ Ring x)) (trans (cong (x +_) (sym (CommutativeRing.-‿inverseʳ Ring x)))
      (trans (sym (CommutativeRing.+-assoc Ring x x (- x))) (trans (cong (_+ (- x)) e)
      (trans (CommutativeRing.+-assoc Ring 0# x (- x)) (trans (CommutativeRing.+-identityˡ Ring _) (CommutativeRing.-‿inverseʳ Ring x))))))

  φ-neg : ∀ a → φ (- a) ≡ - φ a
  φ-neg a = trans (sym (CommutativeRing.+-identityʳ Ring (φ (- a)))) (trans (cong (φ (- a) +_) (sym (CommutativeRing.-‿inverseʳ Ring (φ a))))
    (trans (sym (CommutativeRing.+-assoc Ring _ _ _)) (trans (cong (_+ (- φ a)) (trans (sym (φ-+ (- a) a)) (trans (cong φ (CommutativeRing.-‿inverseˡ Ring a)) φ-0)))
    (CommutativeRing.+-identityˡ Ring _))))

mapP : Poly → Poly
mapP = map φ

coeff-map : ∀ p n → coeff (mapP p) n ≡ φ (coeff p n)
coeff-map [] n = sym φ-0
coeff-map (a ∷ p) zero = refl
coeff-map (a ∷ p) (suc n) = coeff-map p n

map-cong : ∀ {p q} → p ≈ₚ q → mapP p ≈ₚ mapP q
map-cong {p} {q} e = coeffs λ n → trans (coeff-map p n) (trans (cong φ (at e n)) (sym (coeff-map q n)))

map-+ : ∀ p q → mapP (p +ₚ q) ≈ₚ mapP p +ₚ mapP q
map-+ p q = coeffs λ n → trans (coeff-map (p +ₚ q) n) (trans (cong φ (coeff-+ p q n))
  (trans (φ-+ _ _) (sym (trans (coeff-+ (mapP p) (mapP q) n) (cong₂ _+_ (coeff-map p n) (coeff-map q n))))))

map-· : ∀ a p → mapP (a · p) ≈ₚ φ a · mapP p
map-· a p = coeffs λ n → trans (coeff-map (a · p) n) (trans (cong φ (coeff-· a p n))
  (trans (φ-* _ _) (sym (trans (coeff-· (φ a) (mapP p) n) (cong (φ a *_) (coeff-map p n))))))

map-* : ∀ p q → mapP (p *ₚ q) ≈ₚ mapP p *ₚ mapP q
map-* [] q = ≈-refl
map-* (a ∷ p) q = begin
  mapP (a · q +ₚ (0# ∷ p *ₚ q))              ≈⟨ map-+ (a · q) (0# ∷ p *ₚ q) ⟩
  mapP (a · q) +ₚ (φ 0# ∷ mapP (p *ₚ q))     ≈⟨ +-cong (map-· a q) (cons-cong φ-0 (map-* p q)) ⟩
  φ a · mapP q +ₚ (0# ∷ mapP p *ₚ mapP q)    ∎

-- Y − a.
lin : A → Poly
lin a = (- a) ∷ 1# ∷ []

map-lin : ∀ a → mapP (lin a) ≈ₚ lin (φ a)
map-lin a = cons-cong (φ-neg a) (cons-cong φ-1 ≈-refl)

-- ∏ (Y − aᵢ).
orbit-poly : List A → Poly
orbit-poly [] = const 1#
orbit-poly (a ∷ as) = lin a *ₚ orbit-poly as

map-orbit-poly : ∀ as → mapP (orbit-poly as) ≈ₚ orbit-poly (map φ as)
map-orbit-poly [] = cons-cong φ-1 ≈-refl
map-orbit-poly (a ∷ as) = ≈-trans (map-* (lin a) (orbit-poly as)) (*-cong (map-lin a) (map-orbit-poly as))

-- Moving the first factor to the end does not change the product.
rotate : ∀ a as → orbit-poly (as ∷ʳ a) ≈ₚ orbit-poly (a ∷ as)
rotate a [] = ≈-refl
rotate a (b ∷ as) = begin
  lin b *ₚ orbit-poly (as ∷ʳ a)        ≈⟨ *-cong (≈-refl {lin b}) (rotate a as) ⟩
  lin b *ₚ (lin a *ₚ orbit-poly as)    ≈⟨ S.solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) ≈-refl (lin b) (lin a) (orbit-poly as) ⟩
  lin a *ₚ (lin b *ₚ orbit-poly as)    ∎

-- The orbit α, φα, …, φ^(k−1)α.
iter : ℕ → A → A
iter zero a = a
iter (suc k) a = iter k (φ a)

orbit : A → ℕ → List A
orbit a zero = []
orbit a (suc k) = a ∷ orbit (φ a) k

private
  map-orbit : ∀ a k → map φ (orbit a k) ≡ orbit (φ a) k
  map-orbit a zero = refl
  map-orbit a (suc k) = cong (φ a ∷_) (map-orbit (φ a) k)

  orbit-snoc : ∀ a k → orbit a (suc k) ≡ orbit a k ∷ʳ iter k a
  orbit-snoc a zero = refl
  orbit-snoc a (suc k) = cong (a ∷_) (orbit-snoc (φ a) k)

-- If φ^(k+1)(α) = α, the orbit polynomial is fixed by φ.
fixed-poly : ∀ α k → iter (suc k) α ≡ α → mapP (orbit-poly (orbit α (suc k))) ≈ₚ orbit-poly (orbit α (suc k))
fixed-poly α k period = begin
  mapP (orbit-poly (orbit α (suc k)))                ≈⟨ map-orbit-poly (orbit α (suc k)) ⟩
  orbit-poly (map φ (orbit α (suc k)))               ≡⟨ cong orbit-poly (map-orbit α (suc k)) ⟩
  orbit-poly (orbit (φ α) (suc k))                   ≡⟨ cong orbit-poly (trans (orbit-snoc (φ α) k) (cong (orbit (φ α) k ∷ʳ_) period)) ⟩
  orbit-poly (orbit (φ α) k ∷ʳ α)                    ≈⟨ rotate α (orbit (φ α) k) ⟩
  orbit-poly (α ∷ orbit (φ α) k)                     ∎

fixed-coefficients : ∀ α k → iter (suc k) α ≡ α → ∀ n →
  φ (coeff (orbit-poly (orbit α (suc k))) n) ≡ coeff (orbit-poly (orbit α (suc k))) n
fixed-coefficients α k period n = trans (sym (coeff-map (orbit-poly (orbit α (suc k))) n)) (at (fixed-poly α k period) n)

-- α is a root of its orbit polynomial.
root : ∀ α k → eval (orbit-poly (orbit α (suc k))) α ≡ 0#
root α k = trans (eval-* (lin α) (orbit-poly (orbit (φ α) k)) α)
  (trans (cong (_* eval (orbit-poly (orbit (φ α) k)) α) lin-root) (CommutativeRing.zeroˡ Ring _))
  where
  lin-root : eval (lin α) α ≡ 0#
  lin-root = trans (cong (λ v → (- α) + α * v) (trans (cong (1# +_) (zeroʳ α)) (+-identityʳ 1#)))
    (trans (cong ((- α) +_) (CommutativeRing.*-identityʳ Ring α)) (CommutativeRing.-‿inverseˡ Ring α))
