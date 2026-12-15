{-# OPTIONS --safe --without-K #-}
-- Row shears and the first-column block expansion of determinants.
--
--   * `shear`: for G alternating and multilinear in its rows,
--     G(x, w₁ + c₁x, …, w_d + c_dx) = G(x, w₁, …, w_d). Each added
--     multiple of x produces a term with two equal adjacent rows after
--     moving x next to it, and such terms vanish.
--   * `unit-first`: D(e₀, r₁, …, r_n) = D(r₁′, …, r_n′) when every rᵢ has
--     rᵢ(0) = 0, where rᵢ′ drops the first coordinate. Words using letter 0
--     twice vanish, so the sum runs over words in the letters 1, …, n
--     (`box-avoid`), and ε(0, σ + 1) = ε(σ).
--   * `det-block`: if M(i, 0) = 0 for i > 0, then
--     det M = M(0, 0)·det(M(i + 1, j + 1)).
-- Reference: S. Lang, Algebra, revised 3rd ed., Springer GTM 211, 2002,
--   Chapter XIII, §4 (row operations; expansion along a row).
-- Related: Cubical Agda c37782bb4e382dc41035e0970409a0c17b55e6ce,
--   Cubical/Algebra/Determinant/Base.agda (Laplace expansion);
--   Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean,
--   `Matrix.det_updateRow_add_smul_self`, `Matrix.det_succ_column_zero`.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.Block {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (<-cmp)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate; zipWith)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Alternating R using (Alternating)
open import Matrix.Base semiring using (I; Matrix)
open import Matrix.Determinant.Sign R
open import Matrix.Determinant R
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.CauchyBinet R using (Multilinear; D-multilinear)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)

private
  variable k : ℕ

------------------------------------------------------------------------
-- Shears

private
  head-add : ∀ {d} {Φ : Vec (Row k) (suc d) → Carrier} → Multilinear Φ →
    ∀ y x c rs → Φ ((λ l → y l + c * x l) ∷ rs) ≈ Φ (y ∷ rs) + c * Φ (x ∷ rs)
  head-add {k = k} {Φ = Φ} (head , _) y x c rs = begin
    Φ ((λ l → y l + c * x l) ∷ rs)
      ≈⟨ head _ rs ⟩
    sum (λ a → (y a + c * x a) * Φ (I a ∷ rs))
      ≈⟨ sum-cong-≋ {k} (λ a → solve 4 (λ y c x f → (y :+ c :* x) :* f := y :* f :+ c :* (x :* f)) refl (y a) c (x a) (Φ (I a ∷ rs))) ⟩
    sum (λ a → y a * Φ (I a ∷ rs) + c * (x a * Φ (I a ∷ rs)))
      ≈⟨ ∑-distrib-+ {k} _ _ ⟩
    sum (λ a → y a * Φ (I a ∷ rs)) + sum (λ a → c * (x a * Φ (I a ∷ rs)))
      ≈⟨ +-cong (sym (head y rs)) (trans (sym (*-distribˡ-sum {k} c _)) (*-congˡ (sym (head x rs)))) ⟩
    Φ (y ∷ rs) + c * Φ (x ∷ rs) ∎

  head-scale : ∀ {d} {Φ : Vec (Row k) (suc d) → Carrier} → Multilinear Φ →
    ∀ x c rs → Φ ((λ l → c * x l) ∷ rs) ≈ c * Φ (x ∷ rs)
  head-scale {k = k} {Φ = Φ} (head , _) x c rs =
    trans (head _ rs) (trans (sum-cong-≋ {k} (λ a → *-assoc c (x a) _))
      (trans (sym (*-distribˡ-sum {k} c _)) (*-congˡ (sym (head x rs)))))

-- Add cᵢ·x to the i-th of the remaining rows.
sheared : ∀ {d} → Row k → Vec Carrier d → Vec (Row k) d → Vec (Row k) d
sheared x = zipWith (λ c r l → r l + c * x l)

shear : ∀ {d} {G : Vec (Row k) (suc d) → Carrier} → Alternating G → Multilinear G →
  ∀ x cs w → G (x ∷ sheared x cs w) ≈ G (x ∷ w)
shear {d = zero} _ _ x [] [] = refl
shear {d = suc d} {G} ((swap , same) , alt) (_ , ml) x (c ∷ cs) (y ∷ w) = begin
  G (x ∷ (λ l → y l + c * x l) ∷ w′)
    ≈⟨ head-add {Φ = λ v → G (x ∷ v)} (ml x) y x c w′ ⟩
  G (x ∷ y ∷ w′) + c * G (x ∷ x ∷ w′)
    ≈⟨ trans (+-congˡ (trans (*-congˡ (same x w′)) (zeroʳ c))) (+-identityʳ _) ⟩
  G (x ∷ y ∷ w′)
    ≈⟨ swap x y w′ ⟩
  - G (y ∷ x ∷ w′)
    ≈⟨ -‿cong (shear (alt y) (ml y) x cs w) ⟩
  - G (y ∷ x ∷ w)
    ≈⟨ swap x y w ⟨
  G (x ∷ y ∷ w) ∎
  where w′ = sheared x cs w

D-shear : ∀ {d} (x : Row k) cs (w : Vec (Row k) d) → D (x ∷ sheared x cs w) ≈ D (x ∷ w)
D-shear {d = d} = shear {G = D {d = suc d}} (D-alternating (suc d)) D-multilinear

D-scale : ∀ {d} (x : Row k) c (w : Vec (Row k) d) → D ((λ l → c * x l) ∷ w) ≈ c * D (x ∷ w)
D-scale {d = d} x c w = head-scale {Φ = D {d = suc d}} D-multilinear x c w

------------------------------------------------------------------------
-- A first row e₀

private
  box-zero : ∀ {n d} (F : Vec (Fin n) d → Carrier) → (∀ v → F v ≈ 0#) → box F ≈ 0#
  box-zero {d = d} F z = trans (box-cong {d = d} (λ v → trans (z v) (sym (zeroˡ 0#))))
    (trans (box-scale {d = d} 0# (λ _ → 0#)) (zeroˡ _))

  sum-zeros : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zeros zero = refl
  sum-zeros (suc n) = trans (+-identityˡ _) (sum-zeros n)

  -- Words containing the letter 0 contribute nothing.
  box-avoid : ∀ {n d} (F : Vec (Fin (suc n)) d → Carrier) → (∀ σ i → lookup σ i P.≡ Fin.zero → F σ ≈ 0#) →
    box F ≈ box (λ σ → F (map Fin.suc σ))
  box-avoid {d = zero} F _ = refl
  box-avoid {n} {d = suc d} F z = trans (+-congʳ (box-zero (λ σ → F (Fin.zero ∷ σ)) (λ σ → z _ Fin.zero P.refl)))
    (trans (+-identityˡ _) (sum-cong-≋ {n} (λ a → box-avoid (λ σ → F (Fin.suc a ∷ σ)) (λ σ i e → z _ (Fin.suc i) e))))

  sgn-suc : ∀ {n} (a b : Fin n) → sgn (Fin.suc a) (Fin.suc b) ≈ sgn a b
  sgn-suc a b = go (<-cmp a b)
    where
    go : Tri (a Fin.< b) (a P.≡ b) (b Fin.< a) → sgn (Fin.suc a) (Fin.suc b) ≈ sgn a b
    go (tri< a<b _ _) = trans (sgn-< (Data.Nat.Base.s≤s a<b)) (sym (sgn-< a<b))
      where import Data.Nat.Base
    go (tri≈ _ P.refl _) = trans (sgn-self (Fin.suc a)) (sym (sgn-self a))
    go (tri> _ _ b<a) = trans (sgn-> (Data.Nat.Base.s≤s b<a)) (sym (sgn-> b<a))
      where import Data.Nat.Base

  Pr-suc : ∀ {n d} (a : Fin n) (v : Vec (Fin n) d) → Pr (Fin.suc a) (map Fin.suc v) ≈ Pr a v
  Pr-suc a [] = refl
  Pr-suc a (b ∷ v) = *-cong (sgn-suc a b) (Pr-suc a v)

  Pr-zero : ∀ {n d} (v : Vec (Fin n) d) → Pr Fin.zero (map Fin.suc v) ≈ 1#
  Pr-zero [] = refl
  Pr-zero (b ∷ v) = trans (*-cong (sgn-< {a = Fin.zero} {b = Fin.suc b} (Data.Nat.Base.s≤s Data.Nat.Base.z≤n)) (Pr-zero v)) (*-identityˡ 1#)
    where import Data.Nat.Base

  ε-suc : ∀ {n d} (v : Vec (Fin n) d) → ε (map Fin.suc v) ≈ ε v
  ε-suc [] = refl
  ε-suc (a ∷ v) = *-cong (Pr-suc a v) (ε-suc v)

  term-tail : ∀ {n d} (rs : Vec (Row (suc n)) d) σ → term rs (map Fin.suc σ) P.≡ term (map (λ r j → r (Fin.suc j)) rs) σ
  term-tail [] [] = P.refl
  term-tail (r ∷ rs) (a ∷ σ) = P.cong (r (Fin.suc a) *_) (term-tail rs σ)

  term-hit : ∀ {n d} (rs : Vec (Row (suc n)) d) → (∀ i → lookup rs i Fin.zero ≈ 0#) → ∀ σ i → lookup σ i P.≡ Fin.zero → term rs σ ≈ 0#
  term-hit (r ∷ rs) z (a ∷ σ) Fin.zero P.refl = trans (*-congʳ (z Fin.zero)) (zeroˡ _)
  term-hit (r ∷ rs) z (a ∷ σ) (Fin.suc i) e = trans (*-congˡ (term-hit rs (λ i → z (Fin.suc i)) σ i e)) (zeroʳ _)

unit-first : ∀ {n} (rs : Vec (Row (suc n)) n) → (∀ i → lookup rs i Fin.zero ≈ 0#) →
  D (I Fin.zero ∷ rs) ≈ D (map (λ r j → r (Fin.suc j)) rs)
unit-first {n} rs z = begin
  box (λ σ → ε σ * term (I Fin.zero ∷ rs) σ)
    ≈⟨ +-congˡ (trans (sum-cong-≋ {n} (λ a → box-zero {d = n} (λ σ → ε (Fin.suc a ∷ σ) * (0# * term rs σ)) (λ σ → trans (*-congˡ (zeroˡ _)) (zeroʳ _))))
                      (sum-zeros n)) ⟩
  box (λ σ → ε (Fin.zero ∷ σ) * (1# * term rs σ)) + 0#
    ≈⟨ +-identityʳ _ ⟩
  box (λ σ → ε (Fin.zero ∷ σ) * (1# * term rs σ))
    ≈⟨ box-avoid _ (λ σ i e → trans (*-congˡ (trans (*-identityˡ _) (term-hit rs z σ i e))) (zeroʳ _)) ⟩
  box (λ σ → ε (Fin.zero ∷ map Fin.suc σ) * (1# * term rs (map Fin.suc σ)))
    ≈⟨ box-cong {d = n} (λ σ → *-cong (trans (*-cong (Pr-zero σ) (ε-suc σ)) (*-identityˡ _))
                                     (trans (*-identityˡ _) (reflexive (term-tail rs σ)))) ⟩
  box (λ σ → ε σ * term (map (λ r j → r (Fin.suc j)) rs) σ) ∎

------------------------------------------------------------------------
-- Block expansion along the first column

private
  term-cong′ : ∀ {d} (u v : Vec (Row k) d) → (∀ i l → lookup u i l ≈ lookup v i l) → ∀ σ → term u σ ≈ term v σ
  term-cong′ [] [] _ [] = refl
  term-cong′ (x ∷ u) (y ∷ v) e (a ∷ σ) = *-cong (e Fin.zero a) (term-cong′ u v (λ i → e (Fin.suc i)) σ)

D-cong : ∀ {d} (u v : Vec (Row k) d) → (∀ i l → lookup u i l ≈ lookup v i l) → D u ≈ D v
D-cong {d = d} u v e = box-cong {d = d} (λ σ → *-congˡ (term-cong′ u v e σ))

private
  sheared-tabulate : ∀ {n} (x : Row k) (cs : Fin n → Carrier) (R : Fin n → Row k) →
    sheared x (tabulate cs) (tabulate R) P.≡ tabulate (λ i l → R i l + cs i * x l)
  sheared-tabulate {n = zero} x cs R = P.refl
  sheared-tabulate {n = suc n} x cs R = P.cong (_ ∷_) (sheared-tabulate x (λ i → cs (Fin.suc i)) (λ i → R (Fin.suc i)))

  lookup-tab : ∀ {n} (f : Fin n → Row k) i l → lookup (tabulate f) i l ≈ f i l
  lookup-tab f i l = reflexive (P.cong (λ r → r l) (Data.Vec.Properties.lookup∘tabulate f i))
    where import Data.Vec.Properties

det-block : ∀ {n} (M : Matrix (suc n) (suc n)) → (∀ i → M (Fin.suc i) Fin.zero ≈ 0#) →
  det M ≈ M Fin.zero Fin.zero * det (λ i j → M (Fin.suc i) (Fin.suc j))
det-block {n} M below = begin
  det M
    ≈⟨ det-transpose M ⟨
  D ((λ l → M l Fin.zero) ∷ tabulate T)
    ≈⟨ D-cong ((λ l → M l Fin.zero) ∷ tabulate T) ((λ l → a * I Fin.zero l) ∷ tabulate T) first ⟩
  D ((λ l → a * I Fin.zero l) ∷ tabulate T)
    ≈⟨ D-scale (I Fin.zero) a (tabulate T) ⟩
  a * D (I Fin.zero ∷ tabulate T)
    ≈⟨ *-congˡ (D-shear (I Fin.zero) (tabulate cs) (tabulate T)) ⟨
  a * D (I Fin.zero ∷ sheared (I Fin.zero) (tabulate cs) (tabulate T))
    ≈⟨ *-congˡ (reflexive (P.cong (λ w → D (I Fin.zero ∷ w)) (sheared-tabulate (I Fin.zero) cs T))) ⟩
  a * D (I Fin.zero ∷ tabulate S)
    ≈⟨ *-congˡ (unit-first (tabulate S) (λ i → trans (lookup-tab S i Fin.zero) (cleared i))) ⟩
  a * D (map (λ r j → r (Fin.suc j)) (tabulate S))
    ≈⟨ *-congˡ (D-cong (map (λ r j → r (Fin.suc j)) (tabulate S)) (tabulate (λ i j → M (Fin.suc j) (Fin.suc i))) minor) ⟩
  a * det (λ i j → M (Fin.suc j) (Fin.suc i))
    ≈⟨ *-congˡ (det-transpose (λ i j → M (Fin.suc i) (Fin.suc j))) ⟩
  a * det (λ i j → M (Fin.suc i) (Fin.suc j)) ∎
  where
  a = M Fin.zero Fin.zero
  -- Rows 1, …, n of Mᵀ, and the multipliers clearing their first entries.
  T : Fin n → Row (suc n)
  T i l = M l (Fin.suc i)
  cs : Fin n → Carrier
  cs i = - M Fin.zero (Fin.suc i)
  S : Fin n → Row (suc n)
  S i l = T i l + cs i * I Fin.zero l

  first : ∀ i l → lookup ((λ l → M l Fin.zero) ∷ tabulate T) i l ≈ lookup ((λ l → a * I Fin.zero l) ∷ tabulate T) i l
  first Fin.zero Fin.zero = sym (*-identityʳ a)
  first Fin.zero (Fin.suc l) = trans (below l) (sym (zeroʳ a))
  first (Fin.suc i) l = refl

  cleared : ∀ i → S i Fin.zero ≈ 0#
  cleared i = trans (+-congˡ (*-identityʳ _)) (-‿inverseʳ _)

  minor : ∀ i l → lookup (map (λ r j → r (Fin.suc j)) (tabulate S)) i l ≈ lookup (tabulate (λ i j → M (Fin.suc j) (Fin.suc i))) i l
  minor i l = trans (reflexive (P.cong (λ r → r l) (Data.Vec.Properties.lookup-map i (λ r j → r (Fin.suc j)) (tabulate S))))
    (trans (lookup-tab S i (Fin.suc l)) (trans (trans (+-congˡ (zeroʳ _)) (+-identityʳ _))
      (sym (lookup-tab (λ i j → M (Fin.suc j) (Fin.suc i)) i l))))
    where import Data.Vec.Properties
