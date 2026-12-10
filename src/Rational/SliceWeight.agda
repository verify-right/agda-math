{-# OPTIONS --safe --without-K #-}
-- The fixed-weight inclusion weight q_k = (w)_k/(n)_k as a rational.
--
-- For X uniform of weight w ≤ n in {0,1}ⁿ, a fixed k-set lies in X with
-- probability q_k = (w)_k/(n)_k (agda-probability
-- `Probability.SliceMoments.moment`); q_k = 0 for k > n. Then
--   0 ≤ q_k  and  q_{a+b} ≤ q_a·q_b                      (`q-nonneg`, `q-sub`),
-- from the cross-multiplied natural-number inequality
-- `Combinatorics.SliceCorrelation.submultiplicative` by cancelling the
-- positive denominator (n)_{a+b}(n)_a(n)_b. So the fixed-weight slice
-- satisfies the hypotheses of `Combinatorics.ClusterRooted`.
open import Data.Nat.Base using (ℕ; _≤_)
module Rational.SliceWeight (n w : ℕ) (w≤n : w ≤ n) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _*_; 1/_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Data.Product.Base using (∃; _,_)
open import Probability.Rational using (ofℕ; ofℕ-nonneg; ofℕ-suc-positive)
open import Probability.SliceMoments using (ff)
open import Combinatorics.SliceCorrelation using (submultiplicative; ff-split)

private
  ofℕ-+ : ∀ x y → ofℕ (x + y) ≡ ofℕ x ℚ.+ ofℕ y
  ofℕ-+ zero y = sym (QP.+-identityˡ (ofℕ y))
  ofℕ-+ (suc x) y = trans (cong (1ℚ ℚ.+_) (ofℕ-+ x y)) (sym (QP.+-assoc 1ℚ (ofℕ x) (ofℕ y)))

  ofℕ-* : ∀ x y → ofℕ (x ℕ.* y) ≡ ofℕ x * ofℕ y
  ofℕ-* zero y = sym (QP.*-zeroˡ (ofℕ y))
  ofℕ-* (suc x) y = trans (ofℕ-+ y (x ℕ.* y)) (trans (cong (ofℕ y ℚ.+_) (ofℕ-* x y)) (arrange (ofℕ x) (ofℕ y)))
    where arrange : ∀ a b → b ℚ.+ a * b ≡ (1ℚ ℚ.+ a) * b
          arrange = solve-∀

  ofℕ-mono : ∀ {x y} → x ≤ y → ofℕ x ℚ.≤ ofℕ y
  ofℕ-mono {zero} {y} _ = ofℕ-nonneg y
  ofℕ-mono {suc x} {suc y} (ℕ.s≤s le) = QP.+-monoʳ-≤ 1ℚ (ofℕ-mono le)

  inv : ℕ → ℚ
  inv d = 1/_ (ofℕ (suc d)) {{QP.pos⇒nonZero (ofℕ (suc d)) {{ofℕ-suc-positive d}}}}

  inv-r : ∀ d → ofℕ (suc d) * inv d ≡ 1ℚ
  inv-r d = QP.*-inverseʳ (ofℕ (suc d)) {{QP.pos⇒nonZero (ofℕ (suc d)) {{ofℕ-suc-positive d}}}}

  inv-nonneg : ∀ d → 0ℚ ℚ.≤ inv d
  inv-nonneg d = QP.<⇒≤ (QP.positive⁻¹ _ {{QP.1/pos⇒pos (ofℕ (suc d)) {{ofℕ-suc-positive d}}}})

-- a / b, with 0 for b = 0.
ratio : ℕ → ℕ → ℚ
ratio a zero = 0ℚ
ratio a (suc d) = ofℕ a * inv d

q : ℕ → ℚ
q k = ratio (ff w k) (ff n k)

q-nonneg : ∀ k → 0ℚ ℚ.≤ q k
q-nonneg k = go (ff w k) (ff n k)
  where
  go : ∀ a b → 0ℚ ℚ.≤ ratio a b
  go a zero = QP.≤-refl
  go a (suc d) = QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroˡ (inv d)))) (QP.*-monoʳ-≤-nonNeg (inv d) {{ℚ.nonNegative (inv-nonneg d)}} (ofℕ-nonneg a))

private
  -- ratio a (d + 1) · ofℕ (d + 1) = ofℕ a.
  ratio-cancel : ∀ a d → ratio a (suc d) * ofℕ (suc d) ≡ ofℕ a
  ratio-cancel a d = trans (QP.*-assoc (ofℕ a) (inv d) (ofℕ (suc d)))
    (trans (cong (ofℕ a *_) (trans (QP.*-comm (inv d) (ofℕ (suc d))) (inv-r d))) (QP.*-identityʳ (ofℕ a)))

  -- (n)_{a+b} ≠ 0 forces (n)_a ≠ 0.
  left-nonzero : ∀ a b d → ff n (a + b) ≡ suc d → ∃ λ e → ff n a ≡ suc e
  left-nonzero a b d h with ff n a in e
  ... | zero = Data.Empty.⊥-elim (zero≢ (trans (sym (trans (ff-split n a b) (cong (ℕ._* ff (n ℕ.∸ a) b) e))) h))
    where
    import Data.Empty
    zero≢ : 0 ≡ suc d → Data.Empty.⊥
    zero≢ ()
  ... | suc e′ = e′ , refl


q-sub : ∀ a b → q (a + b) ℚ.≤ q a * q b
q-sub a b with ff n (a + b) in hab
... | zero = QP.≤-trans (QP.≤-reflexive refl) (QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroˡ (q b)))) (QP.*-monoʳ-≤-nonNeg (q b) {{ℚ.nonNegative (q-nonneg b)}} (q-nonneg a)))
... | suc d with left-nonzero a b d hab | left-nonzero b a d (trans (cong (ff n) (NP.+-comm b a)) hab)
...   | (da , ha) | (db , hb) = QP.*-cancelʳ-≤-pos P {{ℚ.positive P-pos}} (begin
  ratio (ff w (a + b)) (suc d) * P
    ≡⟨ lhs ⟩
  ofℕ (ff w (a + b) ℕ.* suc da ℕ.* suc db)
    ≤⟨ ofℕ-mono (subst₂ (λ x y → ff w (a + b) ℕ.* x ℕ.* y ≤ suc d ℕ.* ff w a ℕ.* ff w b) ha hb
         (subst (λ z → ff w (a + b) ℕ.* ff n a ℕ.* ff n b ≤ z ℕ.* ff w a ℕ.* ff w b) hab (submultiplicative n w a b w≤n))) ⟩
  ofℕ (suc d ℕ.* ff w a ℕ.* ff w b)
    ≡⟨ rhs ⟩
  (q a * q b) * P ∎)
  where
  open QP.≤-Reasoning
  P = ofℕ (suc d) * ofℕ (suc da) * ofℕ (suc db)
  P-pos : 0ℚ ℚ.< P
  P-pos = QP.positive⁻¹ P {{QP.pos*pos⇒pos (ofℕ (suc d) * ofℕ (suc da)) {{QP.pos*pos⇒pos (ofℕ (suc d)) {{ofℕ-suc-positive d}} (ofℕ (suc da)) {{ofℕ-suc-positive da}}}} (ofℕ (suc db)) {{ofℕ-suc-positive db}}}}
  lhs : ratio (ff w (a + b)) (suc d) * P ≡ ofℕ (ff w (a + b) ℕ.* suc da ℕ.* suc db)
  lhs = trans (arrange (ratio (ff w (a + b)) (suc d)) (ofℕ (suc d)) (ofℕ (suc da)) (ofℕ (suc db)))
    (trans (cong (λ t → t * ofℕ (suc da) * ofℕ (suc db)) (ratio-cancel (ff w (a + b)) d))
      (sym (trans (ofℕ-* (ff w (a + b) ℕ.* suc da) (suc db)) (cong (_* ofℕ (suc db)) (ofℕ-* (ff w (a + b)) (suc da))))))
    where arrange : ∀ r x y z → r * (x * y * z) ≡ r * x * y * z
          arrange = solve-∀
  rhs : ofℕ (suc d ℕ.* ff w a ℕ.* ff w b) ≡ (q a * q b) * P
  rhs rewrite ha | hb = trans (trans (ofℕ-* (suc d ℕ.* ff w a) (ff w b)) (cong (_* ofℕ (ff w b)) (ofℕ-* (suc d) (ff w a))))
    (trans (cong₂ (λ x y → ofℕ (suc d) * x * y) (sym (ratio-cancel (ff w a) da)) (sym (ratio-cancel (ff w b) db)))
      (arrange (ofℕ (suc d)) (ratio (ff w a) (suc da)) (ofℕ (suc da)) (ratio (ff w b) (suc db)) (ofℕ (suc db))))
    where arrange : ∀ s x u y v → s * (x * u) * (y * v) ≡ (x * y) * (s * u * v)
          arrange = solve-∀
