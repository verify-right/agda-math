{-# OPTIONS --safe --without-K #-}
-- Determinants over a commutative ring: alternation, the product formula
-- and multiplicativity.
--
-- A matrix is a word of d rows, each a function Fin m → R. For a word of
-- column indices σ ∈ (Fin m)ᵈ, term(A, σ) = ∏ᵢ A_{iσᵢ}, and
--   D(A) = Σ_σ ε(σ)·term(A, σ),        det A = D(rows of A)   (`D`, `det`),
-- summing over all mᵈ words (`box`); ε vanishes on words with a repeated
-- letter (`Matrix.Determinant.Sign`), so only permutations contribute.
-- Results:
--   * `D-alternating`: D is alternating in the rows (two equal adjacent
--     rows give 0, exchanging adjacent rows negates); it is linear in
--     each row by construction;
--   * `product-expansion`: for A (d × k) and B (k × m),
--       D(AB) = Σ_{τ ∈ (Fin k)ᵈ} term(A, τ)·D(B_τ),
--     where B_τ has rows B_{τ₁}, …, B_{τ_d} (Cauchy–Binet before grouping
--     the words τ by their set of letters);
--   * `det-mul`: det(AB) = det(A)·det(B), since τ ↦ D(B_τ) is alternating
--     and so D(B_τ) = ε(τ)·det B (`Sign.square-alternating`);
--   * `det-identity`, `det-cong`, and the scaling laws
--     det(xᵢNᵢⱼ) = (∏ xᵢ)·det N (`det-row-scale`) and
--     det(Nᵢⱼxⱼ) = det N·∏ xⱼ (`det-column-scale`, via det-mul). With
--     integer quotients Nᵢⱼ these certify ∏ xᵢ ∣ det M for a matrix whose
--     rows (or columns) are divisible by the xᵢ.
-- No division, choice or decidable equality on R is used.
-- References: S. Lang, Algebra, Chapter XIII, §4, Proposition 4.10
--   (uniqueness of alternating forms) and Theorem 4.11 (det(AB));
--   Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean, `Matrix.det_mul`
--   (same expansion over all index maps); constructive counterpart.
-- Related: Cubical Agda (agda/cubical c37782bb4e382dc41035e0970409a0c17b55e6ce),
--   Cubical/Algebra/Determinant/Base.agda (Laplace expansion along any row
--   or column, `detTransp`; no multiplicativity).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; allFin)
open import Data.Vec.Properties using (tabulate-allFin; tabulate-∘)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Alternating R
open import Matrix.Determinant.Sign R using (ε; ε-alternating; square-alternating; ε-identity)
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; delta-left; delta-right)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

private
  variable m k : ℕ

Row : ℕ → Set c
Row m = Fin m → Carrier

------------------------------------------------------------------------
-- Sums over words

box : ∀ {d} → (Vec (Fin m) d → Carrier) → Carrier
box {d = zero} F = F []
box {d = suc d} F = sum (λ a → box (λ v → F (a ∷ v)))

box-cong : ∀ {d} {F G : Vec (Fin m) d → Carrier} → (∀ v → F v ≈ G v) → box F ≈ box G
box-cong {d = zero} e = e []
box-cong {d = suc d} e = sum-cong-≋ (λ a → box-cong (λ v → e (a ∷ v)))

box-scale : ∀ {d} x (F : Vec (Fin m) d → Carrier) → box (λ v → x * F v) ≈ x * box F
box-scale {d = zero} x F = refl
box-scale {d = suc d} x F = trans (sum-cong-≋ (λ a → box-scale {d = d} x (λ v → F (a ∷ v)))) (sym (*-distribˡ-sum x (λ a → box (λ v → F (a ∷ v)))))

sum-box : ∀ {d n} (F : Fin n → Vec (Fin m) d → Carrier) → sum (λ a → box (F a)) ≈ box (λ v → sum (λ a → F a v))
sum-box {d = zero} F = refl
sum-box {d = suc d} F = trans (∑-comm (λ a b → box (λ v → F a (b ∷ v)))) (sum-cong-≋ (λ b → sum-box (λ a v → F a (b ∷ v))))

box-swap : ∀ {d e} (F : Vec (Fin m) d → Vec (Fin k) e → Carrier) →
  box (λ σ → box (λ τ → F σ τ)) ≈ box (λ τ → box (λ σ → F σ τ))
box-swap {d = zero} F = refl
box-swap {d = suc d} F = trans (sum-cong-≋ (λ a → box-swap (λ σ τ → F (a ∷ σ) τ))) (sum-box (λ a τ → box (λ σ → F (a ∷ σ) τ)))

------------------------------------------------------------------------
-- The determinant

term : ∀ {d} → Vec (Row m) d → Vec (Fin m) d → Carrier
term [] [] = 1#
term (r ∷ rs) (a ∷ σ) = r a * term rs σ

-- D with an arbitrary weight in place of ε.
weighted : ∀ {d} → (Vec (Fin m) d → Carrier) → Vec (Row m) d → Carrier
weighted W rs = box (λ σ → W σ * term rs σ)

D : ∀ {d} → Vec (Row m) d → Carrier
D = weighted ε

det : ∀ {n} → Matrix n n → Carrier
det A = D (tabulate A)

private
  sum-neg : ∀ {n} (f : Fin n → Carrier) → sum (λ a → - f a) ≈ - sum f
  sum-neg {zero} f = sym (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))
  sum-neg {suc n} f = trans (+-congˡ (sum-neg (λ a → f (Fin.suc a)))) (solve 2 (λ x y → :- x :+ :- y := :- (x :+ y)) refl _ _)

  box-neg : ∀ {d} (F : Vec (Fin m) d → Carrier) → box (λ σ → - F σ) ≈ - box F
  box-neg F = trans (box-cong (λ σ → solve 1 (λ x → :- x := (:- con (+ 1)) :* x) refl (F σ)))
    (trans (box-scale (- 1#) F) (solve 1 (λ x → (:- con (+ 1)) :* x := :- x) refl _))

  box-zero : ∀ {d} → box {m = m} {d = d} (λ _ → 0#) ≈ 0#
  box-zero {d = d} = trans (box-cong {d = d} {F = λ _ → 0#} {G = λ _ → 0# * 0#} (λ _ → sym (zeroˡ 0#))) (trans (box-scale {d = d} 0# (λ _ → 0#)) (zeroˡ _))

  -- Σ_a Σ_b g(a, b) = 0 if g is antisymmetric with zero diagonal.
  pair-zero : ∀ {n} (g : Fin n → Fin n → Carrier) → (∀ a b → g b a ≈ - g a b) → (∀ a → g a a ≈ 0#) →
    sum (λ a → sum (λ b → g a b)) ≈ 0#
  pair-zero {zero} g anti diag = refl
  pair-zero {suc n} g anti diag = begin
    (g 0F 0F + sum (λ b → g 0F (Fin.suc b))) + sum (λ a → g (Fin.suc a) 0F + sum (λ b → g (Fin.suc a) (Fin.suc b)))
      ≈⟨ +-cong (+-congʳ (diag 0F)) (∑-distrib-+ (λ a → g (Fin.suc a) 0F) (λ a → sum (λ b → g (Fin.suc a) (Fin.suc b)))) ⟩
    (0# + s) + (sum (λ a → g (Fin.suc a) 0F) + rest)
      ≈⟨ +-congˡ (+-congʳ (trans (sum-cong-≋ (λ a → anti 0F (Fin.suc a))) (sum-neg (λ a → g 0F (Fin.suc a))))) ⟩
    (0# + s) + (- s + rest)
      ≈⟨ +-congˡ (+-congˡ (pair-zero (λ a b → g (Fin.suc a) (Fin.suc b)) (λ a b → anti (Fin.suc a) (Fin.suc b)) (λ a → diag (Fin.suc a)))) ⟩
    (0# + s) + (- s + 0#)
      ≈⟨ solve 1 (λ s → (con (+ 0) :+ s) :+ (:- s :+ con (+ 0)) := con (+ 0)) refl s ⟩
    0# ∎
    where
    0F = Fin.zero
    s = sum (λ b → g 0F (Fin.suc b))
    rest = sum (λ a → sum (λ b → g (Fin.suc a) (Fin.suc b)))

-- Expanding the first row.
weighted-first : ∀ {d} (W : Vec (Fin m) (suc d) → Carrier) r (rs : Vec (Row m) d) →
  weighted W (r ∷ rs) ≈ sum (λ a → r a * weighted (λ σ → W (a ∷ σ)) rs)
weighted-first {d = d} W r rs = sum-cong-≋ (λ a → trans (box-cong {d = d} (λ σ → solve 3 (λ w x t → w :* (x :* t) := x :* (w :* t)) refl (W (a ∷ σ)) (r a) (term rs σ)))
  (box-scale (r a) (λ σ → W (a ∷ σ) * term rs σ)))

weighted-alternating : ∀ {d} {W : Vec (Fin m) d → Carrier} → Alternating W → Alternating (weighted {m = m} W)
weighted-alternating {d = zero} _ = tt
weighted-alternating {d = suc zero} {W} (_ , w) = tt , λ _ → tt
weighted-alternating {m = m} {d = suc (suc d)} {W} ((ws , wz) , w) =
  ((λ r s v → swap r s v) , (λ r v → same r v))
  , λ r → alt-cong (λ v → sym (weighted-first W r v)) (alt-sum (λ a v → r a * weighted (λ σ → W (a ∷ σ)) v)
      (λ a → alt-scale (r a) (weighted-alternating (w a))))
  where
  g : Row m → Row m → Vec (Row m) d → Fin m → Fin m → Carrier
  g r s v a b = box (λ σ → W (a ∷ b ∷ σ) * (r a * (s b * term v σ)))
  swap : ∀ r s v → weighted W (r ∷ s ∷ v) ≈ - weighted W (s ∷ r ∷ v)
  swap r s v = begin
    sum (λ a → sum (λ b → g r s v a b))
      ≈⟨ ∑-comm (g r s v) ⟩
    sum (λ b → sum (λ a → g r s v a b))
      ≈⟨ sum-cong-≋ (λ b → sum-cong-≋ (λ a → box-cong (λ σ →
           trans (*-cong (ws a b σ) (solve 3 (λ x y t → x :* (y :* t) := y :* (x :* t)) refl _ _ _))
             (solve 2 (λ w q → (:- w) :* q := :- (w :* q)) refl _ _)))) ⟩
    sum (λ b → sum (λ a → box (λ σ → - (W (b ∷ a ∷ σ) * (s b * (r a * term v σ))))))
      ≈⟨ sum-cong-≋ (λ b → sum-cong-≋ (λ a → box-neg {d = d} (λ σ → W (b ∷ a ∷ σ) * (s b * (r a * term v σ))))) ⟩
    sum (λ b → sum (λ a → - g s r v b a))
      ≈⟨ trans (sum-cong-≋ (λ b → sum-neg (g s r v b))) (sum-neg (λ b → sum (g s r v b))) ⟩
    - sum (λ b → sum (λ a → g s r v b a)) ∎
  same : ∀ r v → weighted W (r ∷ r ∷ v) ≈ 0#
  same r v = pair-zero (g r r v)
    (λ a b → trans (box-cong (λ σ → trans (*-cong (ws b a σ) (solve 3 (λ x y t → y :* (x :* t) := x :* (y :* t)) refl (r a) (r b) _))
                                         (solve 2 (λ w q → (:- w) :* q := :- (w :* q)) refl _ _)))
               (box-neg {d = d} (λ σ → W (a ∷ b ∷ σ) * (r a * (r b * term v σ)))))
    (λ a → trans (box-cong (λ σ → trans (*-congʳ (wz a σ)) (zeroˡ _))) (box-zero {d = d}))

D-alternating : ∀ d → Alternating {X = Row m} {d = d} D
D-alternating d = weighted-alternating (ε-alternating d)

------------------------------------------------------------------------
-- Products

-- The rows of A·B from the rows of A.
rows-times : ∀ {d} → Vec (Row k) d → (Fin k → Row m) → Vec (Row m) d
rows-times rs B = map (λ r j → sum (λ l → r l * B l j)) rs

term-expansion : ∀ {d} (rs : Vec (Row k) d) (B : Fin k → Row m) (σ : Vec (Fin m) d) →
  term (rows-times rs B) σ ≈ box (λ τ → term rs τ * term (map B τ) σ)
term-expansion [] B [] = sym (*-identityˡ 1#)
term-expansion {k = k} {d = suc d} (r ∷ rs) B (a ∷ σ) = begin
  sum (λ l → r l * B l a) * term (rows-times rs B) σ
    ≈⟨ *-congˡ (term-expansion rs B σ) ⟩
  sum (λ l → r l * B l a) * box (λ τ → term rs τ * term (map B τ) σ)
    ≈⟨ *-distribʳ-sum _ (λ l → r l * B l a) ⟩
  sum (λ l → (r l * B l a) * box (λ τ → term rs τ * term (map B τ) σ))
    ≈⟨ sum-cong-≋ (λ l → sym (box-scale {d = d} (r l * B l a) (λ τ → term rs τ * term (map B τ) σ))) ⟩
  sum (λ l → box (λ τ → (r l * B l a) * (term rs τ * term (map B τ) σ)))
    ≈⟨ sum-cong-≋ (λ l → box-cong {d = d} (λ τ → solve 4 (λ x y t u → (x :* y) :* (t :* u) := (x :* t) :* (y :* u)) refl (r l) (B l a) (term rs τ) (term (map B τ) σ))) ⟩
  sum (λ l → box (λ τ → (r l * term rs τ) * (B l a * term (map B τ) σ))) ∎

-- D(AB) = Σ_τ term(A, τ)·D(B_τ), for A (d × k) and B (k × m).
product-expansion : ∀ {d} (rs : Vec (Row k) d) (B : Fin k → Row m) → D (rows-times rs B) ≈ box (λ τ → term rs τ * D (map B τ))
product-expansion {k = k} {m = m} {d = d} rs B = begin
  box (λ σ → ε σ * term (rows-times rs B) σ)
    ≈⟨ box-cong {d = d} (λ σ → trans (*-congˡ (term-expansion rs B σ)) (sym (box-scale {d = d} (ε σ) _))) ⟩
  box (λ σ → box (λ τ → ε σ * (term rs τ * term (map B τ) σ)))
    ≈⟨ box-swap {d = d} {e = d} (λ σ τ → ε σ * (term rs τ * term (map B τ) σ)) ⟩
  box (λ τ → box (λ σ → ε σ * (term rs τ * term (map B τ) σ)))
    ≈⟨ box-cong {d = d} (λ τ → trans (box-cong {d = d} (λ σ → solve 3 (λ e t u → e :* (t :* u) := t :* (e :* u)) refl (ε σ) (term rs τ) (term (map B τ) σ)))
                                     (box-scale {d = d} (term rs τ) (λ σ → ε σ * term (map B τ) σ))) ⟩
  box (λ τ → term rs τ * D (map B τ)) ∎

det-mul : ∀ {n} (A B : Matrix n n) → det (A · B) ≈ det A * det B
det-mul {n} A B = begin
  D (tabulate (A · B))
    ≡⟨ P.cong D (tabulate-∘ (λ r j → sum (λ l → r l * B l j)) A) ⟩
  D (rows-times (tabulate A) B)
    ≈⟨ product-expansion (tabulate A) B ⟩
  box (λ τ → term (tabulate A) τ * D (map B τ))
    ≈⟨ box-cong {d = n} (λ τ → *-congˡ (square-alternating (alt-map B (D-alternating n)) τ)) ⟩
  box (λ τ → term (tabulate A) τ * (ε τ * D (map B (allFin n))))
    ≡⟨ P.cong (λ M → box (λ τ → term (tabulate A) τ * (ε τ * D M))) (P.sym (tabulate-allFin B)) ⟩
  box (λ τ → term (tabulate A) τ * (ε τ * det B))
    ≈⟨ box-cong {d = n} (λ τ → solve 3 (λ t e x → t :* (e :* x) := x :* (e :* t)) refl (term (tabulate A) τ) (ε τ) (det B)) ⟩
  box (λ τ → det B * (ε τ * term (tabulate A) τ))
    ≈⟨ box-scale {d = n} (det B) (λ τ → ε τ * term (tabulate A) τ) ⟩
  det B * det A
    ≈⟨ *-comm _ _ ⟩
  det A * det B ∎

------------------------------------------------------------------------
-- Identity, congruence and scaling

-- The matrix with unit rows e_{v₁}, …, e_{v_d}.
weighted-units : ∀ {d} (W : Vec (Fin m) d → Carrier) (v : Vec (Fin m) d) → weighted W (map I v) ≈ W v
weighted-units W [] = *-identityʳ _
weighted-units W (b ∷ v) = begin
  weighted W (map I (b ∷ v))
    ≈⟨ weighted-first W (I b) (map I v) ⟩
  sum (λ a → I b a * weighted (λ σ → W (a ∷ σ)) (map I v))
    ≈⟨ sum-cong-≋ (λ a → *-congˡ (weighted-units (λ σ → W (a ∷ σ)) v)) ⟩
  sum (λ a → I b a * W (a ∷ v))
    ≈⟨ delta-left b (λ a → W (a ∷ v)) ⟩
  W (b ∷ v) ∎

det-identity : ∀ n → det (I {n}) ≈ 1#
det-identity n = trans (reflexive (P.cong (D {m = n}) (tabulate-allFin (I {n})))) (trans (weighted-units {m = n} ε (allFin n)) (ε-identity n))

private
  term-cong : ∀ {n} {M N : Fin n → Row m} → (∀ i j → M i j ≈ N i j) → ∀ σ → term (tabulate M) σ ≈ term (tabulate N) σ
  term-cong {n = zero} e [] = refl
  term-cong {n = suc n} e (a ∷ σ) = *-cong (e Fin.zero a) (term-cong (λ i → e (Fin.suc i)) σ)

det-cong : ∀ {n} {M N : Matrix n n} → M ≋ N → det M ≈ det N
det-cong {n} e = box-cong {d = n} (λ σ → *-congˡ (term-cong e σ))

-- ∏ᵢ xᵢ.
∏ : ∀ {n} → (Fin n → Carrier) → Carrier
∏ {zero} x = 1#
∏ {suc n} x = x Fin.zero * ∏ (λ i → x (Fin.suc i))

private
  term-scale : ∀ {n} (x : Fin n → Carrier) (N : Fin n → Row m) σ →
    term (tabulate (λ i j → x i * N i j)) σ ≈ ∏ x * term (tabulate N) σ
  term-scale {n = zero} x N [] = sym (*-identityˡ 1#)
  term-scale {n = suc n} x N (a ∷ σ) = trans (*-congˡ (term-scale (λ i → x (Fin.suc i)) (λ i → N (Fin.suc i)) σ))
    (solve 4 (λ p q r t → (p :* q) :* (r :* t) := (p :* r) :* (q :* t)) refl _ _ _ _)

-- Scaling row i by xᵢ multiplies det by ∏ xᵢ.
det-row-scale : ∀ {n} (x : Fin n → Carrier) (N : Matrix n n) → det (λ i j → x i * N i j) ≈ ∏ x * det N
det-row-scale {n} x N = trans (box-cong {d = n} (λ σ → trans (*-congˡ (term-scale x N σ))
    (solve 3 (λ e p t → e :* (p :* t) := p :* (e :* t)) refl (ε σ) (∏ x) (term (tabulate N) σ))))
  (box-scale {d = n} (∏ x) (λ σ → ε σ * term (tabulate N) σ))

-- Scaling column j by xⱼ multiplies det by ∏ xⱼ.
det-column-scale : ∀ {n} (x : Fin n → Carrier) (N : Matrix n n) → det (λ i j → N i j * x j) ≈ det N * ∏ x
det-column-scale {n} x N = begin
  det (λ i j → N i j * x j)
    ≈⟨ det-cong {n} (λ i j → sym (trans (sum-cong-≋ (λ l → solve 3 (λ a b c → a :* (b :* c) := (a :* b) :* c) refl (N i l) (x l) (I l j)))
                                         (delta-right j (λ l → N i l * x l)))) ⟩
  det (N · Dg)
    ≈⟨ det-mul N Dg ⟩
  det N * det Dg
    ≈⟨ *-congˡ (trans (det-row-scale x I) (trans (*-congˡ (det-identity n)) (*-identityʳ _))) ⟩
  det N * ∏ x ∎
  where
  Dg : Matrix n n
  Dg i j = x i * I i j
