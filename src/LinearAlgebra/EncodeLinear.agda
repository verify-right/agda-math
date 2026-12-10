{-# OPTIONS --safe --without-K #-}
-- The kernel parametrization is linear.
--
-- `Elimination.encode e` fills the pivot coordinates of an echelon shape
-- from the free ones (a pivot coordinate is a dot product of later
-- coordinates). It is additive and homogeneous (`encode-+`, `encode-*`),
-- so u ↦ N_A u is a linear map F^(free) → Fⁿ, and its composite with a
-- matrix B is again given by a matrix (`LinearAlgebra.ConditionalAffine`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.EncodeLinear {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import LinearAlgebra.Elimination isField _≟_ inverse
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base as Fin using (Fin)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open CommutativeRing Field using (_+_; _*_; *-comm)

private
  -- Linearity of dot products in the second argument.
  dot-comm : ∀ {n} (r x : Row n) → dot r x ≡ dot x r
  dot-comm {n} r x = Algebra.Properties.CommutativeMonoid.Sum.sum-cong-≋ (CommutativeRing.+-commutativeMonoid Field) {n} (λ i → *-comm (r i) (x i))
    where import Algebra.Properties.CommutativeMonoid.Sum

  dot-+ʳ : ∀ {n} (r x y : Row n) → dot r (λ i → x i + y i) ≡ dot r x + dot r y
  dot-+ʳ r x y = trans (dot-comm r _) (trans (dot-add x y r) (cong₂ _+_ (dot-comm x r) (dot-comm y r)))

  dot-*ʳ : ∀ {n} c (r x : Row n) → dot r (λ i → c * x i) ≡ c * dot r x
  dot-*ʳ c r x = trans (dot-comm r _) (trans (dot-scale c x r) (cong (c *_) (dot-comm x r)))

encode-+ : ∀ {n} (e : Echelon n) (u v : Row (free-count e)) → encode e (λ i → u i + v i) ≐ (λ k → encode e u k + encode e v k)
encode-+ end u v ()
encode-+ (free e) u v Fin.zero = refl
encode-+ (free e) u v (Fin.suc k) = encode-+ e (λ i → u (Fin.suc i)) (λ i → v (Fin.suc i)) k
encode-+ (pivot r e) u v Fin.zero = trans (dot-cong r (encode-+ e u v)) (dot-+ʳ r (encode e u) (encode e v))
encode-+ (pivot r e) u v (Fin.suc k) = encode-+ e u v k

encode-* : ∀ {n} (e : Echelon n) c (u : Row (free-count e)) → encode e (λ i → c * u i) ≐ (λ k → c * encode e u k)
encode-* end c u ()
encode-* (free e) c u Fin.zero = refl
encode-* (free e) c u (Fin.suc k) = encode-* e c (λ i → u (Fin.suc i)) k
encode-* (pivot r e) c u Fin.zero = trans (dot-cong r (encode-* e c u)) (dot-*ʳ c r (encode e u))
encode-* (pivot r e) c u (Fin.suc k) = encode-* e c u k
