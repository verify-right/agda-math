{-# OPTIONS --safe --without-K #-}
-- Weighted sums over tuples with a fixed total weight, by convolution.
--
-- A block is a finite set Fin n with a weight wt : Fin n → ℕ and values
-- val : Fin n → R (R a commutative semiring). For a list of blocks, S(e)
-- sums ∏ᵢ val(xᵢ) over tuples (xᵢ) with Σᵢ wt(xᵢ) = e (`tuples`, defined by
-- choosing the first coordinate). With the weight profile
-- P[k] = Σ_{x : wt x = k} val x of the first block,
--   S_{b ∷ bs}(e) = Σ_{k ≤ e} P_b[k] · S_{bs}(e − k)          (`convolution`),
-- so S is the coefficient [z^e] of ∏_b P_b(z). For a uniform error of
-- weight e split over disjoint regions this is the exact profile sum
-- binom(n, e)·E ∏ gᵢ = [z^e] ∏ Pᵢ(z).
-- Source: HQC decoding-failure analysis (weighted coefficient
--   convolution); generating functions of disjoint unions.
open import Algebra.Bundles using (CommutativeSemiring)
module Combinatorics.WeightedBlocks {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤ᵇ_; _≡ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
import Algebra.RangeSum semiring as RS

record Block : Set c where
  field
    size : ℕ
    wt : Fin size → ℕ
    val : Fin size → Carrier
open Block

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

-- Σ over tuples of total weight e of the product of values.
tuples : List Block → ℕ → Carrier
tuples [] e = [ e ≡ᵇ 0 ]
tuples (b ∷ bs) e = sum (λ x → [ wt b x ≤ᵇ e ] * (val b x * tuples bs (e ∸ wt b x)))

profile : Block → ℕ → Carrier
profile b k = sum (λ x → [ wt b x ≡ᵇ k ] * val b x)

-- (P ∗ Q)(e) = Σ_{k ≤ e} P(k)·Q(e − k).
conv : (ℕ → Carrier) → (ℕ → Carrier) → ℕ → Carrier
conv f g e = RS.sum (suc e) (λ k → f k * g (e ∸ k))

private
  Σ-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
  Σ-cong {n} {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

  -- Exchange a range sum and a finite sum.
  swap : ∀ {m} n (h : Fin m → ℕ → Carrier) → RS.sum n (λ k → sum (λ x → h x k)) ≈ sum (λ x → RS.sum n (h x))
  swap {m} zero h = sym (CM.sum-replicate-zero m)
  swap {m} (suc n) h = trans (+-congˡ (swap n (λ x k → h x (suc k)))) (sym (CM.∑-distrib-+ (λ x → h x 0) (λ x → RS.sum n (λ k → h x (suc k)))))

  ≤ᵇ-<ᵇ : ∀ w e → (w ≤ᵇ e) ≡ (w ℕ.<ᵇ suc e)
  ≤ᵇ-<ᵇ zero e = P.refl
  ≤ᵇ-<ᵇ (suc w) e = P.refl

  -- Σ_{k<n} [w = k]·F(k) = [w < n]·F(w).
  range-delta : ∀ n w (F : ℕ → Carrier) → RS.sum n (λ k → [ w ≡ᵇ k ] * F k) ≈ [ w ℕ.<ᵇ n ] * F w
  range-delta zero w F = sym (zeroˡ (F w))
  range-delta (suc n) w F = trans (RS.sum-last n (λ k → [ w ≡ᵇ k ] * F k)) (trans (+-congʳ (range-delta n w F)) (step (ℕP.<-cmp w n)))
    where
    open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
    open import Data.Bool.Base using (T)
    open import Data.Unit.Base using (tt)
    open import Data.Empty using (⊥-elim)
    import Data.Empty
    is : ∀ {b} → T b → [ b ] ≈ 1#
    is {true} _ = refl
    isn't : ∀ {b} → (T b → Data.Empty.⊥) → [ b ] ≈ 0#
    isn't {false} _ = refl
    isn't {true} h = ⊥-elim (h tt)
    ≢ᵇ : ∀ {a b} → a P.≢ b → T (a ≡ᵇ b) → Data.Empty.⊥
    ≢ᵇ {a} {b} ne t = ne (ℕP.≡ᵇ⇒≡ a b t)
    ≮ᵇ : ∀ {a b} → (a ℕ.< b → Data.Empty.⊥) → T (a ℕ.<ᵇ b) → Data.Empty.⊥
    ≮ᵇ {a} {b} nlt t = nlt (ℕP.<ᵇ⇒< a b t)
    step : _ → [ w ℕ.<ᵇ n ] * F w + [ w ≡ᵇ n ] * F n ≈ [ w ℕ.<ᵇ suc n ] * F w
    step (tri< w<n w≢n _) = trans (+-cong (*-congʳ (is (ℕP.<⇒<ᵇ w<n))) (trans (*-congʳ (isn't (≢ᵇ w≢n))) (zeroˡ _)))
      (trans (+-identityʳ _) (sym (*-congʳ (is (ℕP.<⇒<ᵇ (ℕP.m<n⇒m<1+n w<n))))))
    step (tri≈ w≮n P.refl _) = trans (+-cong (trans (*-congʳ (isn't (≮ᵇ w≮n))) (zeroˡ _)) (*-congʳ (is (ℕP.≡⇒≡ᵇ w w P.refl))))
      (trans (+-identityˡ _) (sym (*-congʳ (is (ℕP.<⇒<ᵇ (ℕP.n<1+n w))))))
    step (tri> _ w≢n n<w) = trans (+-cong (trans (*-congʳ (isn't (≮ᵇ (ℕP.<⇒≯ n<w)))) (zeroˡ _)) (trans (*-congʳ (isn't (≢ᵇ w≢n))) (zeroˡ _)))
      (trans (+-identityˡ _) (sym (trans (*-congʳ (isn't (≮ᵇ (ℕP.≤⇒≯ n<w)))) (zeroˡ _))))

convolution : ∀ b bs e → tuples (b ∷ bs) e ≈ conv (profile b) (tuples bs) e
convolution b bs e = sym (begin
  RS.sum (suc e) (λ k → profile b k * tuples bs (e ∸ k))
    ≈⟨ RS.sum-cong (suc e) (λ k → *-distribʳ-sum (tuples bs (e ∸ k)) (λ x → [ wt b x ≡ᵇ k ] * val b x)) ⟩
  RS.sum (suc e) (λ k → sum (λ x → [ wt b x ≡ᵇ k ] * val b x * tuples bs (e ∸ k)))
    ≈⟨ swap (suc e) (λ x k → [ wt b x ≡ᵇ k ] * val b x * tuples bs (e ∸ k)) ⟩
  sum (λ x → RS.sum (suc e) (λ k → [ wt b x ≡ᵇ k ] * val b x * tuples bs (e ∸ k)))
    ≈⟨ Σ-cong (λ x → trans (RS.sum-cong (suc e) (λ k → *-assoc [ wt b x ≡ᵇ k ] (val b x) (tuples bs (e ∸ k)))) (range-delta (suc e) (wt b x) (λ k → val b x * tuples bs (e ∸ k)))) ⟩
  sum (λ x → [ wt b x ℕ.<ᵇ suc e ] * (val b x * tuples bs (e ∸ wt b x)))
    ≈⟨ Σ-cong (λ x → *-congʳ (reflexive (P.cong [_] (P.sym (≤ᵇ-<ᵇ (wt b x) e))))) ⟩
  sum (λ x → [ wt b x ≤ᵇ e ] * (val b x * tuples bs (e ∸ wt b x))) ∎)
