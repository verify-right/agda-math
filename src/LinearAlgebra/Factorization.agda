{-# OPTIONS --safe --without-K #-}
-- Linear factorization through a matrix: G = F·S iff ker S ⊆ ker G.
--
-- Over a discrete field, for S (r × d) and a row g of length d, exactly
-- one of the following holds (`alternative`):
--   * g is a combination of the rows of S: g = Σ_i F_i S_i;
--   * some v has S·v = 0 and g·v ≠ 0 (a separating kernel vector).
-- The proof follows Gaussian elimination column by column. If column 0 of
-- S is zero, either g₀ ≠ 0 and v = e₀ separates, or both sides drop
-- column 0. If S_p0 = a ≠ 0, eliminate column 0 from S and from g with the
-- same step (`Elimination.Step` applied to S with g on top). A combination
-- of the residual rows lifts by adding a⁻¹(g₀ − Σ_i F_i S_i0) times row p.
-- A separating vector v of the residual system lifts to (r·v, v).
-- Consequences: ker S ⊆ ker G gives an explicit F with G = F·S
-- (`factor`); conversely G = F·S gives ker S ⊆ ker G (`kernel-mono`);
-- `factor?` decides which case holds and returns the witness.
-- This is the finite-dimensional Fredholm alternative (the row space of S
-- is the annihilator of ker S).
-- Constructive counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/LinearAlgebra/Descent/Factorization.lean, `exists_factor_iff_ker_le`
--   (there for linear maps between vector spaces).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter IV, §3 (rank of a matrix; row rank = column rank).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.Factorization {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (any?) renaming (_≟_ to _≟ᶠ_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (if_then_else_)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import Relation.Nullary using (yes; no; ¬?; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; *-comm; zeroʳ; +-identityˡ; +-identityʳ; *-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋; ∑-distrib-+) renaming (sum-replicate-zero to zeros)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribʳ-sum)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_; con)
import Data.Integer.Base as ℤ
open Relation.Binary.PropositionalEquality.≡-Reasoning

-- F·S for a row F of coefficients.
comb : ∀ {r d} → Row r → Matrix r d → Row d
comb F S j = dot F (λ i → S i j)

InRowSpan : ∀ {r d} → Matrix r d → Row d → Set
InRowSpan {r} S g = Σ (Row r) λ F → g ≐ comb F S

Separates : ∀ {r d} → Matrix r d → Row d → Set
Separates {d = d} S g = Σ (Row d) λ v → Kernel S v × dot g v ≢ 0#

private
  dot-zero : ∀ {n} (r : Row n) → dot r (λ _ → 0#) ≡ 0#
  dot-zero {n} r = trans (sum-cong-≋ {n} (λ i → zeroʳ (r i))) (zeros n)

  -- The unit vector δ_k.
  unit : ∀ {n} → Fin n → Row n
  unit k l = if does (l ≟ᶠ k) then 1# else 0#

  dot-unit : ∀ {n} (k : Fin n) (x : Row n) → dot (unit k) x ≡ x k
  dot-unit {suc n} Fin.zero x = trans (cong₂ _+_ (trans (*-comm _ _) (*-identityʳ _))
    (trans (sum-cong-≋ {n} (λ l → trans (*-comm _ _) (zeroʳ _))) (zeros n))) (+-identityʳ _)
  dot-unit {suc n} (Fin.suc k) x = trans (cong₂ _+_ (trans (*-comm _ _) (zeroʳ _)) (dot-unit k (tail x))) (+-identityˡ _)

  -- dot F (x + y·t) = dot F x + (dot F y)·t.
  dot-affine : ∀ {n} (F x y : Row n) t → dot F (λ i → x i + y i * t) ≡ dot F x + dot F y * t
  dot-affine {n} F x y t = trans (sum-cong-≋ {n} (λ i → solve 4 (λ f x y t → f :* (x :+ y :* t) := f :* x :+ (f :* y) :* t) refl (F i) (x i) (y i) t))
    (trans (∑-distrib-+ {n} _ _) (cong (dot F x +_) (sym (*-distribʳ-sum {n} t (λ i → F i * y i)))))

  -- comb (F + c·δ_p) S = comb F S + c·S_p.
  comb-bump : ∀ {r d} (F : Row r) c (p : Fin r) (S : Matrix r d) j →
    comb (λ i → F i + c * unit p i) S j ≡ comb F S j + c * S p j
  comb-bump F c p S j = trans (dot-add F (λ i → c * unit p i) _) (cong (comb F S j +_) (trans (dot-scale c (unit p) _) (cong (c *_) (dot-unit p _))))

  minus-one : ℤ.ℤ
  minus-one = ℤ.-[1+ 0 ]

alternative : ∀ {r d} (S : Matrix r d) (g : Row d) → InRowSpan S g ⊎ Separates S g
alternative {d = zero} S g = inj₁ ((λ _ → 0#) , λ ())
alternative {r} {suc d} S g with any? (λ i → ¬? (S i Fin.zero ≟ 0#))
... | no none = zero-column (g Fin.zero ≟ 0#) (alternative (λ i → tail (S i)) (tail g))
  where
  col : ∀ i → S i Fin.zero ≡ 0#
  col i with S i Fin.zero ≟ 0#
  ... | yes z = z
  ... | no ne = ⊥-elim (none (i , ne))

  zero-column : _ → InRowSpan (λ i → tail (S i)) (tail g) ⊎ Separates (λ i → tail (S i)) (tail g) → InRowSpan S g ⊎ Separates S g
  zero-column (no g₀) _ = inj₂ (cons 1# (λ _ → 0#) , kernel , λ e → g₀ (trans (sym (at g)) e))
    where
    at : ∀ (h : Row (suc d)) → dot h (cons 1# (λ _ → 0#)) ≡ h Fin.zero
    at h = trans (cong₂ _+_ (*-identityʳ _) (dot-zero (tail h))) (+-identityʳ _)
    kernel : Kernel S (cons 1# (λ _ → 0#))
    kernel i = trans (at (S i)) (col i)
  zero-column (yes g₀) (inj₁ (F , eq)) = inj₁ (F , λ
    { Fin.zero → trans g₀ (sym (trans (dot-cong F col) (dot-zero F)))
    ; (Fin.suc j) → eq j })
  zero-column (yes g₀) (inj₂ (v , kernel , sep)) = inj₂ (cons 0# v , kernel′ , λ e → sep (trans (sym (at g)) e))
    where
    at : ∀ (h : Row (suc d)) → dot h (cons 0# v) ≡ dot (tail h) v
    at h = trans (cong (_+ dot (tail h) v) (zeroʳ _)) (+-identityˡ _)
    kernel′ : Kernel S (cons 0# v)
    kernel′ i = trans (at (S i)) (kernel i)
... | yes (p , nz) = lift (alternative (λ i → residual (Fin.suc i)) (residual Fin.zero))
  where
  -- S with g on top; row p of S is row suc p here.
  H : Matrix (suc r) (suc d)
  H = cons g S
  open Step H (Fin.suc p) nz renaming (r to ρ)
  a = S p Fin.zero
  b = proj₁ (inverse a nz)
  ab : a * b ≡ 1#
  ab = proj₂ (inverse a nz)

  lift : InRowSpan (λ i → residual (Fin.suc i)) (residual Fin.zero) ⊎ Separates (λ i → residual (Fin.suc i)) (residual Fin.zero) →
         InRowSpan S g ⊎ Separates S g
  lift (inj₂ (v , kernel , sep)) = inj₂ (x , (λ i → trans (sym (substitute x refl (Fin.suc i))) (kernel i)) ,
                                         λ e → sep (trans (substitute x refl Fin.zero) e))
    where x = cons (dot ρ v) v
  lift (inj₁ (F′ , eq)) = inj₁ (F , spans)
    where
    X₀ = comb F′ S Fin.zero
    c = b * (g Fin.zero + - X₀)
    F : Row r
    F i = F′ i + c * unit p i
    spans : g ≐ comb F S
    spans Fin.zero = sym (begin
      comb F S Fin.zero                   ≡⟨ comb-bump F′ c p S Fin.zero ⟩
      X₀ + c * a                          ≡⟨ solve 4 (λ X b g a → X :+ (b :* (g :+ :- X)) :* a := X :+ (a :* b) :* (g :+ :- X)) refl X₀ b (g Fin.zero) a ⟩
      X₀ + (a * b) * (g Fin.zero + - X₀)  ≡⟨ cong (λ t → X₀ + t * (g Fin.zero + - X₀)) ab ⟩
      X₀ + 1# * (g Fin.zero + - X₀)       ≡⟨ solve 2 (λ X g → X :+ con (ℤ.+ 1) :* (g :+ :- X) := g) refl X₀ (g Fin.zero) ⟩
      g Fin.zero                          ∎)
    spans (Fin.suc k) = begin
      G                                   ≡⟨ solve 4 (λ G g b s → G := (G :+ g :* ((:- b) :* s)) :+ (g :* b) :* s) refl G g₀ b s ⟩
      (G + g₀ * t) + (g₀ * b) * s         ≡⟨ cong (_+ (g₀ * b) * s) (trans (eq k) (dot-affine F′ (λ i → S i (Fin.suc k)) (λ i → S i Fin.zero) t)) ⟩
      (Xₖ + X₀ * t) + (g₀ * b) * s        ≡⟨ solve 5 (λ Xk X b g s → (Xk :+ X :* ((:- b) :* s)) :+ (g :* b) :* s := Xk :+ (b :* (g :+ :- X)) :* s) refl Xₖ X₀ b g₀ s ⟩
      Xₖ + c * s                          ≡⟨ sym (comb-bump F′ c p S (Fin.suc k)) ⟩
      comb F S (Fin.suc k)                ∎
      where
      G = g (Fin.suc k)
      g₀ = g Fin.zero
      s = S p (Fin.suc k)
      t = (- b) * s
      Xₖ = comb F′ S (Fin.suc k)

-- A combination of the rows of S vanishes on ker S.
kernel-mono : ∀ {r d} (S : Matrix r d) (F : Row r) (g : Row d) → g ≐ comb F S → ∀ v → Kernel S v → dot g v ≡ 0#
kernel-mono S F g eq v kernel = begin
  dot g v                                ≡⟨ sum-cong-≋ (λ j → cong (_* v j) (eq j)) ⟩
  dot (comb F S) v                       ≡⟨ sym (dot-dot F S v) ⟩
  dot F (λ i → dot (S i) v)              ≡⟨ dot-cong F kernel ⟩
  dot F (λ _ → 0#)                       ≡⟨ dot-zero F ⟩
  0#                                     ∎

-- A row vanishing on ker S is a combination of the rows of S.
row-factor : ∀ {r d} (S : Matrix r d) (g : Row d) → (∀ v → Kernel S v → dot g v ≡ 0#) → InRowSpan S g
row-factor S g vanish with alternative S g
... | inj₁ span = span
... | inj₂ (v , kernel , sep) = ⊥-elim (sep (vanish v kernel))

-- G factors as F·S iff ker S ⊆ ker G.
Factors : ∀ {p r d} → Matrix p d → Matrix r d → Set
Factors {p} {r} G S = Σ (Matrix p r) λ F → ∀ i → G i ≐ comb (F i) S

factor : ∀ {p r d} (S : Matrix r d) (G : Matrix p d) → (∀ v → Kernel S v → Kernel G v) → Factors G S
factor S G inc = (λ i → proj₁ (fac i)) , λ i → proj₂ (fac i)
  where fac = λ i → row-factor S (G i) (λ v kernel → inc v kernel i)

factor-kernel : ∀ {p r d} (S : Matrix r d) (G : Matrix p d) → Factors G S → ∀ v → Kernel S v → Kernel G v
factor-kernel S G (F , eq) v kernel i = kernel-mono S (F i) (G i) (eq i) v kernel

-- Decide factorization; otherwise return v ∈ ker S and a row i with G_i·v ≠ 0.
factor? : ∀ {p r d} (S : Matrix r d) (G : Matrix p d) → Factors G S ⊎ Σ (Fin p) λ i → Separates S (G i)
factor? {zero} S G = inj₁ ((λ ()) , λ ())
factor? {suc p} S G with alternative S (G Fin.zero) | factor? S (λ i → G (Fin.suc i))
... | inj₂ sep | _ = inj₂ (Fin.zero , sep)
... | inj₁ _ | inj₂ (i , sep) = inj₂ (Fin.suc i , sep)
... | inj₁ (F₀ , eq₀) | inj₁ (F , eq) = inj₁ (cons F₀ F , λ { Fin.zero → eq₀ ; (Fin.suc i) → eq i })
