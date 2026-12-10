{-# OPTIONS --safe --without-K #-}
-- Evaluating polynomials at a square matrix.
--
-- For A ∈ Mat_n(R), p(A) = c₀I + A(c₁I + A(…)) by Horner's scheme
-- (`ev`). Evaluation respects coefficient equality (`ev-cong`) and is a
-- ring homomorphism R[X] → Mat_n(R) (`ev-+`, `ev-·`, `ev-*`, `ev-const`).
-- Its image R[A] is commutative: `atA` is the commutative ring whose
-- elements are polynomials and whose equality is p(A) = q(A). Cofactor
-- identities over R[A] give the Cayley–Hamilton theorem
-- (`Matrix.CayleyHamilton`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter XIV, §3 (the ring R[A] and the characteristic polynomial).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Matrix.Evaluation {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  {n : ℕ} (A : Fin n → Fin n → R)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityˡ; +-identityʳ; zeroˡ; zeroʳ; distribˡ; distribʳ)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
open import Matrix.Base (CommutativeRing.semiring Ring) public using (Matrix; I; O; _≋_) renaming (_·_ to _∙_; ·-assoc to ∙-assoc; ·-identityˡ to ∙-identityˡ; ·-identityʳ to ∙-identityʳ; ·-cong to ∙-cong)
open import Matrix.Base (CommutativeRing.semiring Ring) using (sum-zero)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (sum; sum-cong-≋; ∑-distrib-+; *-distribˡ-sum; *-distribʳ-sum)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; con)
open import Data.Integer.Base using (+_)

Mat : Set
Mat = Matrix n n

infixl 6 _⊞_
_⊞_ : Mat → Mat → Mat
(M ⊞ N) i j = M i j + N i j

_⊙_ : R → Mat → Mat
(c ⊙ M) i j = c * M i j

ev : Poly → Mat
ev [] = O
ev (c ∷ p) = c ⊙ I ⊞ A ∙ ev p

------------------------------------------------------------------------
-- Matrix algebra used below.

private
  ≋-refl : ∀ {M : Mat} → M ≋ M
  ≋-refl i j = refl
  ≋-trans : ∀ {M N L : Mat} → M ≋ N → N ≋ L → M ≋ L
  ≋-trans e f i j = trans (e i j) (f i j)
  ≋-sym : ∀ {M N : Mat} → M ≋ N → N ≋ M
  ≋-sym e i j = sym (e i j)

  ·-distribˡ : ∀ (M N L : Mat) → M ∙ (N ⊞ L) ≋ M ∙ N ⊞ M ∙ L
  ·-distribˡ M N L i j = trans (sum-cong-≋ {n} (λ l → distribˡ (M i l) (N l j) (L l j))) (∑-distrib-+ {n} _ _)

  ·-distribʳ : ∀ (M N L : Mat) → (M ⊞ N) ∙ L ≋ M ∙ L ⊞ N ∙ L
  ·-distribʳ M N L i j = trans (sum-cong-≋ {n} (λ l → distribʳ (L l j) (M i l) (N i l))) (∑-distrib-+ {n} _ _)

  ·-scaleˡ : ∀ c (M N : Mat) → (c ⊙ M) ∙ N ≋ c ⊙ (M ∙ N)
  ·-scaleˡ c M N i j = trans (sum-cong-≋ {n} (λ l → CommutativeRing.*-assoc Ring c (M i l) (N l j))) (sym (*-distribˡ-sum {n} c _))

  ·-scaleʳ : ∀ c (M N : Mat) → M ∙ (c ⊙ N) ≋ c ⊙ (M ∙ N)
  ·-scaleʳ c M N i j = trans (sum-cong-≋ {n} (λ l → solve 3 (λ m c x → m :* (c :* x) := c :* (m :* x)) refl (M i l) c (N l j))) (sym (*-distribˡ-sum {n} c _))

  ·-zeroʳ′ : ∀ (M : Mat) → M ∙ O {n} {n} ≋ O {n} {n}
  ·-zeroʳ′ M i j = trans (sum-cong-≋ {n} (λ l → zeroʳ (M i l))) (sum-zero n)

  O-scale : ∀ c → c ⊙ O {n} {n} ≋ O {n} {n}

  A∙ : ∀ {N N′ : Mat} → N ≋ N′ → A ∙ N ≋ A ∙ N′
  A∙ e = ∙-cong {A = A} {A′ = A} (λ _ _ → refl) e
  O-scale c i j = zeroʳ c

------------------------------------------------------------------------
-- Evaluation is a ring homomorphism.

ev-zero : ∀ {p} → p ≈ₚ [] → ev p ≋ O
ev-zero {[]} z = ≋-refl
ev-zero {c ∷ p} z i j = trans (cong₂ (λ x y → x * I i j + y) (at z 0) (ev-·-zero i j))
  (trans (cong (_+ 0#) (zeroˡ _)) (+-identityʳ 0#))
  where
  ev-·-zero : A ∙ ev p ≋ O
  ev-·-zero = ≋-trans (A∙ (ev-zero {p} (coeffs λ m → at z (suc m)))) (·-zeroʳ′ A)

ev-cong : ∀ {p q} → p ≈ₚ q → ev p ≋ ev q
ev-cong {[]} {q} e = ≋-sym (ev-zero (≈-sym e))
ev-cong {a ∷ p} {[]} e = ev-zero e
ev-cong {a ∷ p} {b ∷ q} e i j = cong₂ (λ x y → x * I i j + y) (≈-head e) (A∙ (ev-cong (≈-tail e)) i j)

ev-+ : ∀ p q → ev (p +ₚ q) ≋ ev p ⊞ ev q
ev-+ [] q i j = sym (+-identityˡ _)
ev-+ (a ∷ p) [] i j = sym (+-identityʳ _)
ev-+ (a ∷ p) (b ∷ q) i j = trans (cong (λ x → (a + b) * I i j + x) (trans (A∙ (ev-+ p q) i j) (·-distribˡ A (ev p) (ev q) i j)))
  (solve 5 (λ a b δ x y → (a :+ b) :* δ :+ (x :+ y) := (a :* δ :+ x) :+ (b :* δ :+ y)) refl a b (I i j) ((A ∙ ev p) i j) ((A ∙ ev q) i j))

ev-· : ∀ c p → ev (c · p) ≋ c ⊙ ev p
ev-· c [] i j = sym (zeroʳ c)
ev-· c (a ∷ p) i j = trans (cong (λ x → (c * a) * I i j + x) (trans (A∙ (ev-· c p) i j) (·-scaleʳ c A (ev p) i j)))
  (solve 4 (λ c a δ x → (c :* a) :* δ :+ c :* x := c :* (a :* δ :+ x)) refl c a (I i j) ((A ∙ ev p) i j))

ev-* : ∀ p q → ev (p *ₚ q) ≋ ev p ∙ ev q
ev-* [] q = ≋-sym (λ i j → trans (sum-cong-≋ {n} (λ l → zeroˡ (ev q l j))) (sum-zero n))
ev-* (a ∷ p) q = ≋-trans (ev-+ (a · q) (0# ∷ p *ₚ q)) (≋-trans step (≋-sym (·-distribʳ (a ⊙ I) (A ∙ ev p) (ev q))))
  where
  step : ev (a · q) ⊞ ev (0# ∷ p *ₚ q) ≋ (a ⊙ I) ∙ ev q ⊞ (A ∙ ev p) ∙ ev q
  step i j = cong₂ _+_ (trans (ev-· a q i j) (sym (trans (·-scaleˡ a I (ev q) i j) (cong (a *_) (∙-identityˡ (ev q) i j)))))
    (trans (cong₂ _+_ (zeroˡ (I i j)) (A∙ (ev-* p q) i j))
    (trans (+-identityˡ _) (sym (∙-assoc A (ev p) (ev q) i j))))

ev-const : ∀ c → ev (const c) ≋ c ⊙ I
ev-const c i j = trans (cong (λ x → c * I i j + x) (·-zeroʳ′ A i j)) (+-identityʳ _)

------------------------------------------------------------------------
-- R[A]: polynomials with equality of values at A.

_≈A_ : Poly → Poly → Set
p ≈A q = ev p ≋ ev q

≈ₚ⇒≈A : ∀ {p q} → p ≈ₚ q → p ≈A q
≈ₚ⇒≈A = ev-cong

atA : CommutativeRing _ _
atA = record
  { Carrier = Poly ; _≈_ = _≈A_ ; _+_ = _+ₚ_ ; _*_ = _*ₚ_ ; -_ = -ₚ_ ; 0# = [] ; 1# = const 1#
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = ≋-refl ; sym = ≋-sym ; trans = ≋-trans }
                ; ∙-cong = λ {p} {p′} {q} {q′} e f → ≋-trans (ev-+ p q) (≋-trans (λ i j → cong₂ _+_ (e i j) (f i j)) (≋-sym (ev-+ p′ q′))) }
              ; assoc = λ p q r → ≈ₚ⇒≈A (+-assoc p q r) }
            ; identity = (λ p → ≋-refl) , (λ p → ≈ₚ⇒≈A (+-identityʳₚ p)) }
          ; inverse = (λ p → ≈ₚ⇒≈A (-ₚ-inverseˡ p)) , (λ p → ≈ₚ⇒≈A (-ₚ-inverseʳ p))
          ; ⁻¹-cong = λ {p} {q} e → ≋-trans (ev-cong (neg-· p)) (≋-trans (ev-· (- 1#) p)
              (≋-trans (λ i j → cong ((- 1#) *_) (e i j)) (≋-sym (≋-trans (ev-cong (neg-· q)) (ev-· (- 1#) q))))) }
        ; comm = λ p q → ≈ₚ⇒≈A (+-comm p q) }
      ; *-cong = λ {p} {p′} {q} {q′} e f → ≋-trans (ev-* p q) (≋-trans (∙-cong e f) (≋-sym (ev-* p′ q′)))
      ; *-assoc = λ p q r → ≈ₚ⇒≈A (*-assoc p q r)
      ; *-identity = (λ p → ≈ₚ⇒≈A (*-identityˡ p)) , (λ p → ≈ₚ⇒≈A (*-identityʳ p))
      ; distrib = (λ p q r → ≈ₚ⇒≈A (*-distribˡ p q r)) , (λ p q r → ≈ₚ⇒≈A (*-distribʳ q r p)) }
    ; *-comm = λ p q → ≈ₚ⇒≈A (*-comm p q) } }
  where open import Data.Product.Base using (_,_)
