{-# OPTIONS --safe --without-K #-}
-- The kernel parametrization is linear.
--
-- `Elimination.encode e` fills the pivot coordinates of an echelon shape
-- from the free ones (a pivot coordinate is a dot product of later
-- coordinates). It is additive and homogeneous (`encode-+`, `encode-*`).
-- Its matrix N_e (`matrix`) is built by the same recursion: a free column
-- contributes a unit row, a pivot row r contributes r·N. Then
-- encode e u = N_e·u (`encode-matrix`), and composites B·N_e are again
-- matrices (`LinearAlgebra.ConditionalAffine`).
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
import Data.Nat.Base as ℕ
open import Data.Vec.Functional using () renaming (_∷_ to cons)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open CommutativeRing Field using (_+_; _*_; *-comm; 0#; 1#; zeroˡ; *-identityˡ; +-identityˡ; +-identityʳ)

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

------------------------------------------------------------------------
-- The matrix of the parametrization.

-- Σ_j r_j·(Σ_k N_jk u_k) = Σ_k (Σ_j r_j N_jk)·u_k.
dot-dot : ∀ {a b} (r : Row a) (N : Fin a → Row b) (u : Row b) →
  dot r (λ j → dot (N j) u) ≡ dot (λ k → dot r (λ j → N j k)) u
dot-dot {a} {b} r N u = trans (sum-cong-≋ {a} (λ j → *-distribˡ-sum {b} (r j) _))
  (trans (∑-comm {a} {b} _) (sum-cong-≋ {b} (λ k → trans (sum-cong-≋ {a} (λ j → sym (*-assoc (r j) (N j k) (u k))))
    (sym (*-distribʳ-sum {a} (u k) (λ j → r j * N j k))))))
  where
  open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋; ∑-comm)
  open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum; *-distribʳ-sum)
  open CommutativeRing Field using (*-assoc)

matrix : ∀ {n} (e : Echelon n) → Fin n → Row (free-count e)
matrix (free e) Fin.zero = cons 1# (λ _ → 0#)
matrix (free e) (Fin.suc j) = cons 0# (matrix e j)
matrix (pivot r e) Fin.zero = λ k → dot r (λ j → matrix e j k)
matrix (pivot r e) (Fin.suc j) = matrix e j

encode-matrix : ∀ {n} (e : Echelon n) (u : Row (free-count e)) → encode e u ≐ (λ j → dot (matrix e j) u)
encode-matrix end u ()
encode-matrix (free e) u Fin.zero = sym (trans (cong₂ _+_ (*-identityˡ _) (trans (sum-cong-≋ {free-count e} (λ k → zeroˡ (u (Fin.suc k)))) (zeros (free-count e)))) (+-identityʳ _))
  where
  open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
  zeros : ∀ k → sum {k} (λ _ → 0#) ≡ 0#
  zeros ℕ.zero = refl
  zeros (ℕ.suc k) = trans (+-identityˡ _) (zeros k)
encode-matrix (free e) u (Fin.suc j) = trans (encode-matrix e (λ k → u (Fin.suc k)) j) (sym (trans (cong (_+ dot (matrix e j) (λ k → u (Fin.suc k))) (zeroˡ (u Fin.zero))) (+-identityˡ _)))
encode-matrix (pivot r e) u Fin.zero = trans (dot-cong r (encode-matrix e u)) (dot-dot r (matrix e) u)
encode-matrix (pivot r e) u (Fin.suc j) = encode-matrix e u j
