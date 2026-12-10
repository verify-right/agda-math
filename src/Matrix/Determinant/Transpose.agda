{-# OPTIONS --safe --without-K #-}
-- det(Aᵀ) = det A over a commutative ring (`det-transpose`).
--
-- A square word σ : Fin n → Fin n either repeats a letter, and then
-- ε(σ) = 0 (`ε-repeat`), or has an inverse word (`classify`, by search and
-- the pigeonhole principle). For inverse words, ε(σ⁻¹) = ε(σ)
-- (`ε-inverse`), from ε(ρ∘τ) = ε(ρ)·ε(τ) (`ε-compose`) and ε(σ)² = 1
-- (`ε-square`). The two Leibniz sums
--   det Aᵀ = Σ_σ ε(σ) ∏_j A(σⱼ, j),   det A = Σ_τ ε(τ) ∏_i A(i, τᵢ)
-- are related through the 0/1 kernel K(σ, τ) = ∏_i δ(σ(τᵢ), i), which is 1
-- exactly when σ∘τ = id: for each σ the left summand equals
-- ε(σ)·Σ_τ K(σ, τ)∏_i A(i, τᵢ), and for each τ, Σ_σ ε(σ)K(σ, τ) = ε(τ).
-- Exchanging the two sums gives the theorem. The reindexing uses stdlib
-- `sum-permute` for products.
-- References: S. Lang, Algebra, revised 3rd ed., Springer GTM 211, 2002,
--   Chapter XIII, §4, Proposition 4.9 (det ᵗA = det A); Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean, `Matrix.det_transpose`
--   and Mathlib/GroupTheory/Perm/Sign.lean, `Equiv.Perm.sign_mul`,
--   `Equiv.Perm.sign_inv` (related results for ε).
-- Related: Cubical Agda c37782bb4e382dc41035e0970409a0c17b55e6ce,
--   Cubical/Algebra/Determinant/Base.agda, `detTransp` (Laplace-expansion
--   determinant).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.Transpose {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Fin.Base as Fin using (Fin; punchOut; _<_)
open import Data.Fin.Properties using (_≟_; any?; <-cmp; _<?_; pigeonhole; punchOut-injective; <⇒≢; 0≢1+n; suc-injective)
open import Data.Fin.Permutation using (permutation)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate; allFin)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate-∘; map-lookup-allFin; lookup-map)
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum *-commutativeMonoid
  using () renaming (sum to prod; sum-permute to prod-permute; sum-cong-≋ to prod-cong)
open import Algebra.Alternating R using (alt-map)
open import Matrix.Base semiring using (I; Matrix)
open import Matrix.Determinant.Sign R
open import Matrix.Determinant R
open import Matrix.CauchyBinet R using (pick; I-diag; I-off)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_; :-_)

------------------------------------------------------------------------
-- Repeated letters or an inverse

Repeat : ∀ {n} → (Fin n → Fin n) → Set
Repeat σ = ∃₂ λ i j → i < j × σ i P.≡ σ j

record Inverse {n} (σ : Fin n → Fin n) : Set where
  field
    inv : Fin n → Fin n
    right : ∀ i → σ (inv i) P.≡ i
    left : ∀ b → inv (σ b) P.≡ b

private
  missing : ∀ {n} (σ : Fin n → Fin n) (i : Fin n) → (∀ b → ¬ σ b P.≡ i) → Repeat σ
  missing {suc n} σ i miss with pigeonhole (ℕ.n<1+n n) (λ x → punchOut {i = i} {j = σ x} (λ e → miss x (P.sym e)))
  ... | a , b , a<b , eq = a , b , a<b , punchOut-injective {i = i} (λ e → miss a (P.sym e)) (λ e → miss b (P.sym e)) eq

classify : ∀ {n} (σ : Fin n → Fin n) → Repeat σ ⊎ Inverse σ
classify σ with any? (λ i → any? (λ j → (i <? j) ×? (σ i ≟ σ j)))
... | yes r = inj₁ r
... | no none = inj₂ (record { inv = λ i → proj₁ (hit i) ; right = λ i → proj₂ (hit i) ; left = λ b → injective (proj₂ (hit (σ b))) })
  where
  injective : ∀ {a b} → σ a P.≡ σ b → a P.≡ b
  injective {a} {b} eq with <-cmp a b
  ... | tri< a<b _ _ = ⊥-elim (none (a , b , a<b , eq))
  ... | tri≈ _ a≡b _ = a≡b
  ... | tri> _ _ b<a = ⊥-elim (none (b , a , b<a , P.sym eq))
  hit : ∀ i → ∃ λ b → σ b P.≡ i
  hit i with any? (λ b → σ b ≟ i)
  ... | yes h = h
  ... | no miss = ⊥-elim (none (missing σ i (λ b e → miss (b , e))))

------------------------------------------------------------------------
-- Signs

private
  variable m : ℕ

  Pr-hit : ∀ {d} a (v : Vec (Fin m) d) j → lookup v j P.≡ a → Pr a v ≈ 0#
  Pr-hit a (b ∷ v) Fin.zero P.refl = trans (*-congʳ (sgn-self b)) (zeroˡ _)
  Pr-hit a (b ∷ v) (Fin.suc j) eq = trans (*-congˡ (Pr-hit a v j eq)) (zeroʳ _)

  sgn-square : ∀ {a b : Fin m} → ¬ a P.≡ b → sgn a b * sgn a b ≈ 1#
  sgn-square {a = a} {b} ne = go (<-cmp a b)
    where
    go : Tri (a < b) (a P.≡ b) (b < a) → sgn a b * sgn a b ≈ 1#
    go (tri< a<b _ _) = trans (*-cong (sgn-< a<b) (sgn-< a<b)) (*-identityˡ 1#)
    go (tri≈ _ e _) = ⊥-elim (ne e)
    go (tri> _ _ b<a) = trans (*-cong (sgn-> b<a) (sgn-> b<a))
      (trans (solve 1 (λ x → (:- x) :* (:- x) := x :* x) refl 1#) (*-identityˡ 1#))

  Pr-square : ∀ {d} a (v : Vec (Fin m) d) → (∀ j → ¬ lookup v j P.≡ a) → Pr a v * Pr a v ≈ 1#
  Pr-square a [] _ = *-identityˡ 1#
  Pr-square a (b ∷ v) miss = trans (solve 2 (λ s p → (s :* p) :* (s :* p) := (s :* s) :* (p :* p)) refl _ _)
    (trans (*-cong (sgn-square (λ e → miss Fin.zero (P.sym e))) (Pr-square a v (λ j → miss (Fin.suc j)))) (*-identityˡ 1#))

ε-repeat : ∀ {d} (v : Vec (Fin m) d) {i j} → i < j → lookup v i P.≡ lookup v j → ε v ≈ 0#
ε-repeat (a ∷ v) {Fin.zero} {Fin.suc j} _ eq = trans (*-congʳ (Pr-hit a v j (P.sym eq))) (zeroˡ _)
ε-repeat (a ∷ v) {Fin.suc i} {Fin.suc j} (s≤s i<j) eq = trans (*-congˡ (ε-repeat v i<j eq)) (zeroʳ _)

ε-square : ∀ {d} (v : Vec (Fin m) d) → (∀ i j → lookup v i P.≡ lookup v j → i P.≡ j) → ε v * ε v ≈ 1#
ε-square [] _ = *-identityˡ 1#
ε-square (a ∷ v) inj = trans (solve 2 (λ p e → (p :* e) :* (p :* e) := (p :* p) :* (e :* e)) refl _ _)
  (trans (*-cong (Pr-square a v (λ j e → 0≢1+n (P.sym (inj (Fin.suc j) Fin.zero e))))
                 (ε-square v (λ i j e → suc-injective (inj (Fin.suc i) (Fin.suc j) e))))
         (*-identityˡ 1#))

-- ε(ρ∘τ) = ε(τ)·ε(ρ).
ε-compose : ∀ {n} (ρ τ : Vec (Fin n) n) → ε (map (lookup ρ) τ) ≈ ε τ * ε ρ
ε-compose {n} ρ τ = trans (square-alternating (alt-map (lookup ρ) (ε-alternating n)) τ)
  (*-congˡ (reflexive (P.cong ε (map-lookup-allFin ρ))))

ε-inverse : ∀ {n} (ρ : Vec (Fin n) n) (h : Inverse (lookup ρ)) → ε (tabulate (Inverse.inv h)) ≈ ε ρ
ε-inverse {n} ρ h = begin
  ε w                     ≈⟨ trans (*-congˡ (ε-square ρ injective)) (*-identityʳ _) ⟨
  ε w * (ε ρ * ε ρ)       ≈⟨ *-assoc _ _ _ ⟨
  ε w * ε ρ * ε ρ         ≈⟨ *-congʳ (trans (sym (ε-compose ρ w)) (trans (reflexive (P.cong ε composite)) (ε-identity n))) ⟩
  1# * ε ρ                ≈⟨ *-identityˡ _ ⟩
  ε ρ                     ∎
  where
  open Inverse h
  w = tabulate inv
  injective : ∀ a b → lookup ρ a P.≡ lookup ρ b → a P.≡ b
  injective a b eq = P.trans (P.sym (left a)) (P.trans (P.cong inv eq) (left b))
  composite : map (lookup ρ) w P.≡ allFin n
  composite = P.trans (P.sym (tabulate-∘ (lookup ρ) inv)) (tabulate-cong right)

------------------------------------------------------------------------
-- The transpose

private
  term-prod : ∀ {d} (rs : Vec (Row m) d) σ → term rs σ ≈ prod (λ i → lookup rs i (lookup σ i))
  term-prod [] [] = refl
  term-prod (r ∷ rs) (a ∷ σ) = *-congˡ (term-prod rs σ)

  prod-zero : ∀ {n} (f : Fin n → Carrier) k → f k ≈ 0# → prod f ≈ 0#
  prod-zero f Fin.zero z = trans (*-congʳ z) (zeroˡ _)
  prod-zero f (Fin.suc k) z = trans (*-congˡ (prod-zero (λ i → f (Fin.suc i)) k z)) (zeroʳ _)

  I-reflect : ∀ {n} {a b c d : Fin n} → (a P.≡ b → c P.≡ d) → (c P.≡ d → a P.≡ b) → I a b ≈ I c d
  I-reflect {a = a} {b} {c} {d} f g with a ≟ b | c ≟ d
  ... | yes P.refl | yes P.refl = trans (I-diag a) (sym (I-diag c))
  ... | yes e | no ne = ⊥-elim (ne (f e))
  ... | no ne | yes e = ⊥-elim (ne (g e))
  ... | no ne₁ | no ne₂ = trans (I-off ne₁) (sym (I-off ne₂))

  term-tabulate : ∀ {n} (A : Matrix n n) σ → term (tabulate A) σ ≈ prod (λ i → A i (lookup σ i))
  term-tabulate {n} A σ = trans (term-prod (tabulate A) σ)
    (prod-cong {n} (λ i → reflexive (P.cong (λ r → r (lookup σ i)) (lookup∘tabulate A i))))

  box-zero : ∀ {n d} (F : Vec (Fin n) d → Carrier) → (∀ v → F v ≈ 0#) → box F ≈ 0#
  box-zero {d = d} F z = trans (box-cong {d = d} (λ v → trans (z v) (sym (zeroˡ 0#))))
    (trans (box-scale {d = d} 0# (λ _ → 0#)) (zeroˡ _))

module _ {n} (A : Matrix n n) where
  private
    P : Vec (Fin n) n → Carrier
    P τ = prod (λ i → A i (lookup τ i))

    Pᵀ : Vec (Fin n) n → Carrier
    Pᵀ σ = prod (λ j → A (lookup σ j) j)

    -- K σ τ = [σ∘τ = id].
    K : Vec (Fin n) n → Vec (Fin n) n → Carrier
    K σ τ = prod (λ i → I (lookup σ (lookup τ i)) i)

    -- K σ is the point mass at σ⁻¹.
    K-inverse : ∀ σ (h : Inverse (lookup σ)) τ → K σ τ ≈ term (map I (tabulate (Inverse.inv h))) τ
    K-inverse σ h τ = sym (trans (term-prod (map I w) τ) (prod-cong {n} (λ i → trans
      (reflexive (P.cong (λ r → r (lookup τ i)) (P.trans (lookup-map i I w) (P.cong I (lookup∘tabulate inv i)))))
      (I-reflect (λ e → P.trans (P.cong (lookup σ) (P.sym e)) (right i))
                 (λ e → P.trans (P.cong inv (P.sym e)) (left _))))))
      where
      open Inverse h
      w = tabulate inv

    first : ∀ σ → ε σ * Pᵀ σ ≈ ε σ * box (λ τ → K σ τ * P τ)
    first σ with classify (lookup σ)
    ... | inj₁ (i , j , i<j , eq) = trans (*-congʳ z) (trans (zeroˡ _) (sym (trans (*-congʳ z) (zeroˡ _))))
      where z = ε-repeat σ i<j eq
    ... | inj₂ h = *-congˡ (begin
      prod (λ j → A (lookup σ j) j)
        ≈⟨ prod-permute (λ j → A (lookup σ j) j) (permutation inv (lookup σ) left right) ⟩
      prod (λ i → A (lookup σ (inv i)) (inv i))
        ≈⟨ prod-cong {n} (λ i → reflexive (P.cong₂ A (right i) (P.sym (lookup∘tabulate inv i)))) ⟩
      P w
        ≈⟨ pick w P ⟨
      box (λ τ → term (map I w) τ * P τ)
        ≈⟨ box-cong {d = n} (λ τ → *-congʳ (K-inverse σ h τ)) ⟨
      box (λ τ → K σ τ * P τ) ∎)
      where
      open Inverse h
      w = tabulate inv

    second : ∀ τ → box (λ σ → ε σ * K σ τ) ≈ ε τ
    second τ with classify (lookup τ)
    ... | inj₁ (i , j , i<j , eq) = trans (box-zero (λ σ → ε σ * K σ τ) (λ σ → trans (*-congˡ (K-zero σ)) (zeroʳ _)))
          (sym (ε-repeat τ i<j eq))
      where
      K-zero : ∀ σ → K σ τ ≈ 0#
      K-zero σ with lookup σ (lookup τ i) ≟ i
      ... | no ne = prod-zero _ i (I-off ne)
      ... | yes e = prod-zero _ j (I-off (λ e′ → <⇒≢ i<j (P.trans (P.sym e) (P.trans (P.cong (lookup σ) eq) e′))))
    ... | inj₂ h = begin
      box (λ σ → ε σ * K σ τ)
        ≈⟨ box-cong {d = n} (λ σ → *-congˡ (kernel σ)) ⟩
      box (λ σ → ε σ * term (map I u) σ)
        ≈⟨ trans (box-cong {d = n} (λ σ → *-comm _ _)) (pick u ε) ⟩
      ε u
        ≈⟨ ε-inverse τ h ⟩
      ε τ ∎
      where
      open Inverse h
      u = tabulate inv
      kernel : ∀ σ → K σ τ ≈ term (map I u) σ
      kernel σ = begin
        prod (λ i → I (lookup σ (lookup τ i)) i)
          ≈⟨ prod-permute _ (permutation inv (lookup τ) left right) ⟩
        prod (λ a → I (lookup σ (lookup τ (inv a))) (inv a))
          ≈⟨ prod-cong {n} (λ a → I-reflect {a = lookup σ (lookup τ (inv a))} {inv a} {lookup u a} {lookup σ a}
               (λ e → P.trans (lookup∘tabulate inv a) (P.trans (P.sym e) (P.cong (lookup σ) (right a))))
               (λ e → P.trans (P.cong (lookup σ) (right a)) (P.trans (P.sym e) (lookup∘tabulate inv a)))) ⟩
        prod (λ a → I (lookup u a) (lookup σ a))
          ≈⟨ prod-cong {n} (λ a → reflexive (P.cong (λ r → r (lookup σ a)) (lookup-map a I u))) ⟨
        prod (λ a → lookup (map I u) a (lookup σ a))
          ≈⟨ term-prod (map I u) σ ⟨
        term (map I u) σ ∎

  det-transpose : det (λ i j → A j i) ≈ det A
  det-transpose = begin
    box (λ σ → ε σ * term (tabulate (λ i j → A j i)) σ)
      ≈⟨ box-cong {d = n} (λ σ → trans (*-congˡ (term-tabulate (λ i j → A j i) σ)) (first σ)) ⟩
    box (λ σ → ε σ * box (λ τ → K σ τ * P τ))
      ≈⟨ box-cong {d = n} (λ σ → sym (box-scale {d = n} (ε σ) _)) ⟩
    box (λ σ → box (λ τ → ε σ * (K σ τ * P τ)))
      ≈⟨ box-swap {d = n} {e = n} (λ σ τ → ε σ * (K σ τ * P τ)) ⟩
    box (λ τ → box (λ σ → ε σ * (K σ τ * P τ)))
      ≈⟨ box-cong {d = n} (λ τ → trans (box-cong {d = n} (λ σ → trans (sym (*-assoc _ _ _)) (*-comm _ _)))
                                       (trans (box-scale {d = n} (P τ) _) (*-comm _ _))) ⟩
    box (λ τ → box (λ σ → ε σ * K σ τ) * P τ)
      ≈⟨ box-cong {d = n} (λ τ → *-congʳ (second τ)) ⟩
    box (λ τ → ε τ * P τ)
      ≈⟨ box-cong {d = n} (λ τ → *-congˡ (term-tabulate A τ)) ⟨
    det A ∎
