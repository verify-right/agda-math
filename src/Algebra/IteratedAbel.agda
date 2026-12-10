{-# OPTIONS --safe --without-K #-}
-- Iterated Abel summation for product test functions on a box.
--
-- On the box {0, …, N − 1}ᵈ take a weight w and a product test
-- F(x) = ∏ᵢ fᵢ(xᵢ) with fᵢ(x) = Σ_{k≤x} gᵢ(k). Let
-- H(k) = Σ_{x ≥ k} w(x) be the upper-orthant tail of w (`H`, defined one
-- coordinate at a time from `Algebra.AbelSummation.tail`). Then
--   Σ_x w(x) F(x) = Σ_k H(k) ∏ᵢ gᵢ(kᵢ)              (`iterated-abel`).
-- The proof applies the one-dimensional `abel` to the first coordinate
-- and induction to the rest; the box sums commute with tails by finite
-- Fubini (`sum-box`). With w = p − q for two laws, H ≥ 0 (upper-orthant
-- dominance) and gᵢ ≥ 0 give E_p F ≥ E_q F (`Order.iterated-abel-nonneg`);
-- bounds on the marginals of p − q alone do not suffice.
-- Provenance: the iterated Abel summation over products in
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23 (H(k) = Σ_{x ≥ k}(p − q)(x), gᵢ the increments of fᵢ); derived
--   extension of `Algebra.AbelSummation.abel`.
open import Algebra.Bundles using (CommutativeSemiring)
import Probability.Order
open import Data.Nat.Base using (ℕ)
module Algebra.IteratedAbel {c ℓ} (R : CommutativeSemiring c ℓ) (N : ℕ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (zero; suc; _∸_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-scaleˡ; sum-swap)
open import Algebra.AbelSummation R using (accumulate; tail; abel)

-- Σ over the box {0, …, N − 1}ᵈ.
box : ∀ d → (Vec ℕ d → Carrier) → Carrier
box zero F = F []
box (suc d) F = sum N (λ a → box d (λ x → F (a ∷ x)))

box-cong : ∀ d {F G : Vec ℕ d → Carrier} → (∀ x → F x ≈ G x) → box d F ≈ box d G
box-cong zero h = h []
box-cong (suc d) h = sum-cong N (λ a → box-cong d (λ x → h (a ∷ x)))

box-scale : ∀ d y (F : Vec ℕ d → Carrier) → box d (λ x → y * F x) ≈ y * box d F
box-scale zero y F = refl
box-scale (suc d) y F = trans (sum-cong N (λ a → box-scale d y _)) (sum-scaleˡ N y _)

sum-box : ∀ n d (F : ℕ → Vec ℕ d → Carrier) → sum n (λ a → box d (F a)) ≈ box d (λ x → sum n (λ a → F a x))
sum-box n zero F = refl
sum-box n (suc d) F = trans (sum-swap n N (λ a b → box d (λ x → F a (b ∷ x))))
  (sum-cong N (λ b → sum-box n d (λ a x → F a (b ∷ x))))

-- ∏ᵢ fᵢ(xᵢ) with fᵢ = accumulate gᵢ, and ∏ᵢ gᵢ(kᵢ).
accumulated increments : ∀ {d} → Vec (ℕ → Carrier) d → Vec ℕ d → Carrier
accumulated [] [] = 1#
accumulated (g ∷ gs) (a ∷ x) = accumulate g a * accumulated gs x
increments [] [] = 1#
increments (g ∷ gs) (k ∷ x) = g k * increments gs x

-- H(k) = Σ_{x ≥ k} w(x).
H : ∀ d → (Vec ℕ d → Carrier) → Vec ℕ d → Carrier
H zero w [] = w []
H (suc d) w (k ∷ ks) = tail N (λ a → H d (λ x → w (a ∷ x)) ks) k

iterated-abel : ∀ d (w : Vec ℕ d → Carrier) gs →
  box d (λ x → w x * accumulated gs x) ≈ box d (λ k → increments gs k * H d w k)
iterated-abel zero w [] = *-comm _ _
iterated-abel (suc d) w (g ∷ gs) = begin
  sum N (λ a → box d (λ x → w (a ∷ x) * (accumulate g a * accumulated gs x)))
    ≈⟨ sum-cong N (λ a → trans (box-cong d (λ x → x∙yz≈y∙xz _ _ _)) (box-scale d _ _)) ⟩
  sum N (λ a → accumulate g a * box d (λ x → w (a ∷ x) * accumulated gs x))
    ≈⟨ sum-cong N (λ a → trans (*-congˡ (iterated-abel d (λ x → w (a ∷ x)) gs)) (*-comm _ _)) ⟩
  sum N (λ a → W a * accumulate g a)
    ≈⟨ abel N W g ⟩
  sum N (λ k → g k * tail N W k)
    ≈⟨ sum-cong N (λ k → *-congˡ (sum-box (N ∸ k) d (λ a k′ → increments gs k′ * H d (λ x → w ((k ℕ.+ a) ∷ x)) k′))) ⟩
  sum N (λ k → g k * box d (λ k′ → sum (N ∸ k) (λ a → increments gs k′ * H d (λ x → w ((k ℕ.+ a) ∷ x)) k′)))
    ≈⟨ sum-cong N (λ k → *-congˡ (box-cong d (λ k′ → sum-scaleˡ (N ∸ k) _ _))) ⟩
  sum N (λ k → g k * box d (λ k′ → increments gs k′ * H (suc d) w (k ∷ k′)))
    ≈⟨ sum-cong N (λ k → trans (sym (box-scale d (g k) _)) (box-cong d (λ k′ → sym (*-assoc _ _ _)))) ⟩
  sum N (λ k → box d (λ k′ → (g k * increments gs k′) * H (suc d) w (k ∷ k′))) ∎
  where
  W : ℕ → Carrier
  W a = box d (λ k → increments gs k * H d (λ x → w (a ∷ x)) k)
  x∙yz≈y∙xz : ∀ x y z → x * (y * z) ≈ y * (x * z)
  x∙yz≈y∙xz x y z = trans (sym (*-assoc x y z)) (trans (*-congʳ (*-comm x y)) (*-assoc y x z))

module Order {ℓ′} (O : Probability.Order.Ordered R ℓ′) where
  open Probability.Order.Ordered O
  open import Probability.Order R using (module Properties)
  open import Data.Unit.Polymorphic.Base using (⊤)
  open import Data.Product.Base using (_×_; _,_)

  -- Nonnegative increments in every coordinate.
  All : ∀ {d} → Vec (ℕ → Carrier) d → Set ℓ′
  All [] = ⊤
  All (g ∷ gs) = (∀ k → 0# ≤ g k) × All gs

  private
    sum-nonneg : ∀ n {f} → (∀ j → 0# ≤ f j) → 0# ≤ sum n f
    sum-nonneg zero h = ≤-reflexive refl
    sum-nonneg (suc n) h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h 0) (sum-nonneg n (λ j → h (suc j))))

    box-nonneg : ∀ d {F} → (∀ x → 0# ≤ F x) → 0# ≤ box d F
    box-nonneg zero h = h []
    box-nonneg (suc d) h = sum-nonneg N (λ a → box-nonneg d (λ x → h (a ∷ x)))

    mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
    mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

    increments-nonneg : ∀ {d} (gs : Vec (ℕ → Carrier) d) → All gs → ∀ k → 0# ≤ increments gs k
    increments-nonneg [] _ [] = 0≤1
    increments-nonneg (g ∷ gs) (g≥0 , gs≥0) (k ∷ ks) = mul-nonneg (g≥0 k) (increments-nonneg gs gs≥0 ks)

  iterated-abel-nonneg : ∀ d (w : Vec ℕ d → Carrier) gs → All gs → (∀ k → 0# ≤ H d w k) →
    0# ≤ box d (λ x → w x * accumulated gs x)
  iterated-abel-nonneg d w gs gs≥0 H≥0 = ≤-trans
    (box-nonneg d (λ k → mul-nonneg (increments-nonneg gs gs≥0 k) (H≥0 k)))
    (≤-reflexive (sym (iterated-abel d w gs)))
