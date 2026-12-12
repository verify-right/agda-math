{-# OPTIONS --safe --without-K #-}
-- The LLL potential drops on an exchange.
--
-- For vectors a = (b₀, …, b_{k−1}) and p = b_k, q = b_{k+1}, write (a, p)
-- for the family with p appended. Gram–Schmidt of (a, q) is the
-- Gram–Schmidt family of a followed by the reduction of q
-- (`gram-schmidt-snoc`), so by `Lattice.GramDeterminantProduct`
--   det Gram(a, q) = (∏ⱼ ‖b*ⱼ‖²) · ‖reduce q‖²,
--   det Gram(a, p) = (∏ⱼ ‖b*ⱼ‖²) · ‖b*_k‖².
-- If the Lovász condition fails with parameter δ, `Lattice.SwapNorm`
-- gives ‖reduce q‖² ≤ δ‖b*_k‖², hence
--   det Gram(a, q) ≤ δ · det Gram(a, p)                          (`potential-drop`),
-- over an ordered commutative ring in which ⟨v, v⟩ ≥ 0. This is the change
-- of the prefix Gram determinant at the exchanged position; the other
-- prefixes keep their determinants (not formalized here).
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, "Factoring
-- polynomials with rational coefficients", Math. Ann. 261 (1982),
-- 515–534, §1.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
import Lattice.GramSchmidt as GS
module Lattice.SwapPotential {r ℓ ℓ′} (R : CommutativeRing r ℓ) (D : GS.Division R)
  {v} {V : Set v} (F : GS.Form R V)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; inject₁; fromℕ)
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.Reasoning.Setoid setoid
open GS R using (View; view; old; new; snoc; snoc-old; snoc-new)
open GS.Form F
open GS.Orthogonalize R D F
open import Lattice.GramDeterminantProduct R D F using (gram; gram-product)
open import Matrix.Determinant R using (det)
open import Matrix.Determinant.Triangular R using (prod; prod-cong)
open import Lattice.SwapNorm R D F using (module Exchange)

private
  vsum-cong : ∀ {k} {f g : Fin k → V} → (∀ i → f i E.≡ g i) → vsum f E.≡ vsum g
  vsum-cong {zero} e = E.refl
  vsum-cong {suc k} e = E.cong₂ _⊕_ (e F.zero) (vsum-cong (λ i → e (F.suc i)))

  reduce-cong : ∀ {k} {c c′ : Fin k → V} → (∀ i → c i E.≡ c′ i) → ∀ u → reduce c u E.≡ reduce c′ u
  reduce-cong e u = E.cong (u ⊖_) (vsum-cong (λ j → E.cong (λ t → coefficient u t ⊙ t) (e j)))

  snoc-cong : ∀ {k} {f g : Fin k → V} {x y} → (∀ i → f i E.≡ g i) → x E.≡ y → ∀ j → snoc f x j E.≡ snoc g y j
  snoc-cong {zero} e E.refl F.zero = E.refl
  snoc-cong {suc k} e ex F.zero = e F.zero
  snoc-cong {suc k} e ex (F.suc j) = snoc-cong (λ i → e (F.suc i)) ex j

gram-schmidt-cong : ∀ {k} {a b : Fin k → V} → (∀ i → a i E.≡ b i) → ∀ j → gram-schmidt a j E.≡ gram-schmidt b j
gram-schmidt-cong {zero} e ()
gram-schmidt-cong {suc k} {a} {b} e = snoc-cong star (E.trans (E.cong (λ u → reduce (gram-schmidt (λ i → a (inject₁ i))) u) (e (fromℕ k))) (reduce-cong star (b (fromℕ k))))
  where
  star = gram-schmidt-cong {k} (λ i → e (inject₁ i))

gram-schmidt-snoc : ∀ {k} (a : Fin k → V) q j →
  gram-schmidt (snoc a q) j E.≡ snoc (gram-schmidt a) (reduce (gram-schmidt a) q) j
gram-schmidt-snoc {k} a q = snoc-cong star (E.trans (E.cong (λ u → reduce (gram-schmidt (λ i → snoc a q (inject₁ i))) u) (snoc-new a q))
  (reduce-cong star q))
  where
  star = gram-schmidt-cong (λ i → snoc-old a q i)

private
  snoc-map : ∀ {k} (h : V → Carrier) (f : Fin k → V) y j → h (snoc f y j) E.≡ snoc (λ i → h (f i)) (h y) j
  snoc-map {zero} h f y F.zero = E.refl
  snoc-map {suc k} h f y F.zero = E.refl
  snoc-map {suc k} h f y (F.suc j) = snoc-map h (λ i → f (F.suc i)) y j

  prod-snoc : ∀ {k} (f : Fin k → Carrier) x → prod (snoc f x) ≈ prod f * x
  prod-snoc {zero} f x = trans (*-identityʳ x) (sym (*-identityˡ x))
  prod-snoc {suc k} f x = trans (*-congˡ (prod-snoc (λ i → f (F.suc i)) x)) (sym (*-assoc _ _ _))

module _ (aniso : Anisotropic) (square : ∀ u → 0# ≤ ⟨ u , u ⟩) {k} (a : Fin k → V) (p q : V) where

  private
    star = gram-schmidt a
    x = reduce star p
    y = reduce star q
    P = prod (λ j → ⟨ star j , star j ⟩)

    -- det Gram(a, t) = P · ‖reduce star t‖².
    gram-snoc : ∀ t → det (gram (snoc a t)) ≈ P * ⟨ reduce star t , reduce star t ⟩
    gram-snoc t = begin
      det (gram (snoc a t))
        ≈⟨ gram-product aniso (snoc a t) ⟩
      prod (λ j → ⟨ gram-schmidt (snoc a t) j , gram-schmidt (snoc a t) j ⟩)
        ≈⟨ prod-cong (λ j → reflexive (E.trans (E.cong (λ u → ⟨ u , u ⟩) (gram-schmidt-snoc a t j)) (snoc-map (λ u → ⟨ u , u ⟩) star (reduce star t) j))) ⟩
      prod (snoc (λ j → ⟨ star j , star j ⟩) ⟨ reduce star t , reduce star t ⟩)
        ≈⟨ prod-snoc {k} (λ j → ⟨ star j , star j ⟩) ⟨ reduce star t , reduce star t ⟩ ⟩
      P * ⟨ reduce star t , reduce star t ⟩ ∎

    P-nonneg : 0# ≤ P
    P-nonneg = go star
      where
      open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
      go : ∀ {m} (s : Fin m → V) → 0# ≤ prod (λ j → ⟨ s j , s j ⟩)
      go {zero} s = 0≤1
      go {suc m} s = ≤-trans (≤-reflexive (sym (zeroʳ ⟨ s F.zero , s F.zero ⟩)))
        (≤-trans (*-mono-nonneg (square (s F.zero)) (go (λ j → s (F.suc j)))) (≤-reflexive refl))

  potential-drop : ∀ δ →
    ⟨ reduce (snoc star x) q , reduce (snoc star x) q ⟩ + coefficient q x * coefficient q x * ⟨ x , x ⟩ ≤ δ * ⟨ x , x ⟩ →
    det (gram (snoc a q)) ≤ δ * det (gram (snoc a p))
  potential-drop δ lovasz = ≤-trans (≤-reflexive (gram-snoc q))
    (≤-trans (*-mono-nonneg P-nonneg (Exchange.lovasz-drop aniso a p q _≤_ (λ e h → ≤-trans (≤-reflexive e) h) δ lovasz))
      (≤-reflexive (trans (solve-swap P δ ⟨ x , x ⟩) (*-congˡ (sym (gram-snoc p))))))
    where
    solve-swap : ∀ a b c → a * (b * c) ≈ b * (a * c)
    solve-swap a b c = trans (sym (*-assoc a b c)) (trans (*-congʳ (*-comm a b)) (*-assoc b a c))
