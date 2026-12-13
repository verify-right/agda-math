{-# OPTIONS --safe --without-K #-}
-- Coprime powers of linear factors at unit-separated points.
--
-- Over any commutative ring, p and q are coprime (`Cop`) if u·p + v·q = 1
-- for explicit u, v. Coprimality is symmetric and closed under products
-- (`cop-mul`): (u p + v q)(u′ p′ + v′ q) = 1 gives
--   u u′ · p p′ + (u p v′ + v u′ p′ + v v′ q) · q = 1.
-- If b − a has the inverse ε, then ε·(X − a) − ε·(X − b) = 1, so X − a and
-- X − b are coprime (`lin-cop`), hence so are (X − a)^m and (X − b)^n
-- (`pow-cop`) with explicit Bézout coefficients, without factorials,
-- domains or residue fields. If both p and q divide f, then f = f·(u p + v q)
-- shows that p·q divides f (`coprime-divides`). By induction, if
-- (X − aᵢ)^mᵢ ∣ f at unit-separated points aᵢ, then Πᵢ (X − aᵢ)^mᵢ ∣ f
-- (`product-divides`): the explicit divisibility half of the Chinese
-- remainder theorem R[X]/Π(X − aᵢ)^mᵢ ≅ Π R[X]/(X − aᵢ)^mᵢ.
-- Independent derivation; the Bézout identity for comaximal ideals is
-- standard (e.g. Atiyah–Macdonald, Prop. 1.10).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.Polynomial.Coprime {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
import Ring.IntegerSolver polyRing as P
open import Algebra.Bundles using (CommutativeRing)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

-- X − a and its powers.
lin : A → Poly
lin a = (⊖ a) ∷ 𝟙 ∷ []

pow : Poly → ℕ → Poly
pow p zero = const 𝟙
pow p (suc m) = p *ₚ pow p m

Cop : Poly → Poly → Set
Cop p q = Σ Poly λ u → Σ Poly λ v → u *ₚ p +ₚ v *ₚ q ≈ₚ const 𝟙

cop-sym : ∀ {p q} → Cop p q → Cop q p
cop-sym (u , v , h) = v , u , ≈-trans (+-comm (v *ₚ _) (u *ₚ _)) h

cop-mul : ∀ {p p′ q} → Cop p q → Cop p′ q → Cop (p *ₚ p′) q
cop-mul {p} {p′} {q} (u , v , h) (u′ , v′ , h′) =
  u *ₚ u′ , u *ₚ p *ₚ v′ +ₚ v *ₚ u′ *ₚ p′ +ₚ v *ₚ v′ *ₚ q ,
  ≈-trans (P.solve 7 (λ u v u′ v′ p p′ q →
      (u P.:* u′) P.:* (p P.:* p′) P.:+ (u P.:* p P.:* v′ P.:+ v P.:* u′ P.:* p′ P.:+ v P.:* v′ P.:* q) P.:* q
      P.:= (u P.:* p P.:+ v P.:* q) P.:* (u′ P.:* p′ P.:+ v′ P.:* q)) ≈-refl u v u′ v′ p p′ q)
    (≈-trans (*-cong h h′) (P.solve 0 (P.con (+ 1) P.:* P.con (+ 1) P.:= P.con (+ 1)) ≈-refl))

cop-one : ∀ q → Cop (const 𝟙) q
cop-one q = const 𝟙 , [] , ≈-trans (+-congʳ-≈) (P.solve 0 (P.con (+ 1) P.:* P.con (+ 1) P.:= P.con (+ 1)) ≈-refl)
  where +-congʳ-≈ = P.solve 1 (λ q → P.con (+ 1) P.:* P.con (+ 1) P.:+ P.con (+ 0) P.:* q P.:= P.con (+ 1) P.:* P.con (+ 1)) ≈-refl q

-- If (b − a)·ε = 1 then X − a and X − b are coprime.
lin-cop : ∀ a b ε → (b ⊕ (⊖ a)) ⊗ ε ≡ 𝟙 → Cop (lin a) (lin b)
lin-cop a b ε h = (ε ∷ []) , ((⊖ ε) ∷ []) , coeffs go
  where
  go : ∀ n → coeff ((ε ∷ []) *ₚ lin a +ₚ ((⊖ ε) ∷ []) *ₚ lin b) n ≡ coeff (const 𝟙) n
  go zero = trans (solve 3 (λ ε a b → (ε :* (:- a) :+ con (+ 0)) :+ ((:- ε) :* (:- b) :+ con (+ 0)) := (b :+ (:- a)) :* ε) refl ε a b) h
  go (suc zero) = solve 1 (λ ε → ε :* con (+ 1) :+ (:- ε) :* con (+ 1) := con (+ 0)) refl ε
  go (suc (suc n)) = refl

-- Powers are coprime as well.
cop-pow-left : ∀ {p q} → Cop p q → ∀ m → Cop (pow p m) q
cop-pow-left c zero = cop-one _
cop-pow-left c (suc m) = cop-mul c (cop-pow-left c m)

pow-cop : ∀ a b ε → (b ⊕ (⊖ a)) ⊗ ε ≡ 𝟙 → ∀ m n → Cop (pow (lin a) m) (pow (lin b) n)
pow-cop a b ε h m n = cop-sym (cop-pow-left (cop-sym (cop-pow-left (lin-cop a b ε h) m)) n)

-- Coprime divisors multiply.
coprime-divides : ∀ {p q f} → Cop p q → p ∣ f → q ∣ f → (p *ₚ q) ∣ f
coprime-divides {p} {q} {f} (u , v , h) (divides g eg) (divides k ek) = divides (u *ₚ k +ₚ v *ₚ g) $
  ≈-trans (≈-sym (≈-trans (*-congʳ f h) (P.solve 1 (λ f → f P.:* P.con (+ 1) P.:= f) ≈-refl f)))
  (≈-trans (≈-trans (*-congʳ f ≈-refl) (≈-trans (≈-trans (≈-trans (P.solve 5 (λ f u p v q → f P.:* (u P.:* p P.:+ v P.:* q) P.:= u P.:* p P.:* f P.:+ v P.:* q P.:* f) ≈-refl f u p v q) (+-cong (*-congʳ (u *ₚ p) ek) (*-congʳ (v *ₚ q) eg))) ≈-refl) ≈-refl))
    (P.solve 7 (λ u p k q v g r → u P.:* p P.:* (k P.:* q) P.:+ v P.:* q P.:* (g P.:* p) P.:= (u P.:* k P.:+ v P.:* g) P.:* (p P.:* q)) ≈-refl u p k q v g q))
  where open import Function.Base using (_$_)

------------------------------------------------------------------------
-- Several points with multiplicities

-- (a, m) stands for the factor (X − a)^m.
Roots : Set
Roots = List (A × ℕ)

factors : Roots → Poly
factors [] = const 𝟙
factors ((a , m) ∷ rs) = pow (lin a) m *ₚ factors rs

-- The difference of two points is a unit, with an inverse as witness.
UnitSep : A × ℕ → A × ℕ → Set _
UnitSep (a , _) (b , _) = Σ A λ ε → (b ⊕ (⊖ a)) ⊗ ε ≡ 𝟙

Divide : Poly → Roots → Set _
Divide f rs = All (λ r → pow (lin (proj₁ r)) (proj₂ r) ∣ f) rs

cop-factors : ∀ a m rs → All (UnitSep (a , m)) rs → Cop (pow (lin a) m) (factors rs)
cop-factors a m [] [] = [] , const 𝟙 , P.solve 1 (λ p → P.con (+ 0) P.:* p P.:+ P.con (+ 1) P.:* P.con (+ 1) P.:= P.con (+ 1)) ≈-refl (pow (lin a) m)
cop-factors a m ((b , n) ∷ rs) ((ε , h) ∷ sep) =
  cop-sym (cop-mul (cop-sym (pow-cop a b ε h m n)) (cop-sym (cop-factors a m rs sep)))

-- Divisibility by each factor gives divisibility by the product.
product-divides : ∀ {f} rs → AllPairs UnitSep rs → Divide f rs → factors rs ∣ f
product-divides {f} [] [] [] = divides f (≈-sym (P.solve 1 (λ f → f P.:* P.con (+ 1) P.:= f) ≈-refl f))
product-divides {f} ((a , m) ∷ rs) (sep ∷ seps) (d ∷ ds) =
  coprime-divides (cop-factors a m rs sep) d (product-divides rs seps ds)
