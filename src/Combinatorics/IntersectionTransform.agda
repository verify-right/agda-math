{-# OPTIONS --safe --without-K #-}
-- Falling-factorial Vandermonde and the fixed-weight intersection transform.
--
--   Σ_{j ≤ r} C(r, j)·(x)_j·(y)_{r−j} = (x + y)_r          (`falling-vandermonde`)
-- follows from Vandermonde's identity Σ_j C(x, j)C(y, r − j) = C(x + y, r)
-- (agda-probability `Probability.Shells.vandermonde`) after multiplying by
-- r! = C(r, j)·j!·(r − j)!.
--
-- Intersection transform. Let X be uniform of weight w in {0,1}ⁿ and
-- condition on a seed U ⊆ X of size m; put N = n − m, W = w − m,
-- Q = n − w = N − W. An edge e with |e| = k meeting U in r points needs
-- the other k − r points from the remaining sample, with conditional
-- probability (W)_{k−r}/(N)_{k−r}. Cross-multiplied by (N)_k this is
--   (W)_{t}·(W − t + Q)_r = Σ_{j ≤ r} C(r, j)·(W)_{t + (r − j)}·(Q)_j
-- with t = k − r (`transform`; for W ≥ t, W − t + Q = N − t). So the
-- conditional inclusion probability is Σ_j C(r, j)·a_j with nonnegative
-- a_j = (W)_{k−j}(Q)_j/(N)_k independent of e, and summing over a
-- hypergraph H gives f_H(U) = Σ_j a_j·M_j(U), M_j(U) = Σ_e C(|e ∩ U|, j).
-- Source: HQC seed-free moments report, §2 (general intersection
--   transform; derived finite adaptation of Harel–Mousset–Samotij,
--   arXiv:1904.08212v2, §3).
module Combinatorics.IntersectionTransform where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s; _!)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (choose; upto)
open import Probability.SliceMoments using (ff; choose-factorial; choose-self)
open import Probability.Shells using (vandermonde)
open import Combinatorics.SliceCorrelation using (ff-split)

private
  upto-cong : ∀ {f g : ℕ → ℕ} r → (∀ j → j ≤ r → f j ≡ g j) → upto f r ≡ upto g r
  upto-cong zero h = h zero z≤n
  upto-cong (suc r) h = cong₂ _+_ (upto-cong r (λ j le → h j (NP.m≤n⇒m≤1+n le))) (h (suc r) NP.≤-refl)

  upto-scale : ∀ c (f : ℕ → ℕ) r → upto (λ j → c * f j) r ≡ c * upto f r
  upto-scale c f zero = refl
  upto-scale c f (suc r) = trans (cong (_+ c * f (suc r)) (upto-scale c f r)) (sym (NP.*-distribˡ-+ c (upto f r) (f (suc r))))

  -- (n)_n = n!.
  ff-self : ∀ n → ff n n ≡ n !
  ff-self n = trans (sym (choose-factorial n n)) (trans (cong (_* (n !)) (choose-self n)) (NP.*-identityˡ (n !)))

  -- C(r, j)·j!·(r − j)! = r! for j ≤ r.
  multinomial : ∀ r j → j ≤ r → choose r j * (j ! * (r ∸ j) !) ≡ r !
  multinomial r j j≤r = begin
    choose r j * (j ! * (r ∸ j) !)    ≡⟨ sym (NP.*-assoc (choose r j) (j !) ((r ∸ j) !)) ⟩
    choose r j * j ! * (r ∸ j) !      ≡⟨ cong₂ _*_ (choose-factorial r j) (sym (ff-self (r ∸ j))) ⟩
    ff r j * ff (r ∸ j) (r ∸ j)       ≡⟨ sym (ff-split r j (r ∸ j)) ⟩
    ff r (j + (r ∸ j))                ≡⟨ cong (ff r) (NP.m+[n∸m]≡n j≤r) ⟩
    ff r r                            ≡⟨ ff-self r ⟩
    r ! ∎
    where open ≡-Reasoning

falling-vandermonde : ∀ x y r → upto (λ j → choose r j * (ff x j * ff y (r ∸ j))) r ≡ ff (x + y) r
falling-vandermonde x y r = begin
  upto (λ j → choose r j * (ff x j * ff y (r ∸ j))) r
    ≡⟨ upto-cong r (λ j j≤r → term j j≤r) ⟩
  upto (λ j → r ! * (choose x j * choose y (r ∸ j))) r
    ≡⟨ upto-scale (r !) _ r ⟩
  r ! * upto (λ j → choose x j * choose y (r ∸ j)) r
    ≡⟨ cong (r ! *_) (vandermonde x y r) ⟩
  r ! * choose (x + y) r
    ≡⟨ trans (NP.*-comm (r !) _) (choose-factorial (x + y) r) ⟩
  ff (x + y) r ∎
  where
  open ≡-Reasoning
  term : ∀ j → j ≤ r → choose r j * (ff x j * ff y (r ∸ j)) ≡ r ! * (choose x j * choose y (r ∸ j))
  term j j≤r = begin
    choose r j * (ff x j * ff y (r ∸ j))
      ≡⟨ cong (λ t → choose r j * t) (cong₂ _*_ (sym (choose-factorial x j)) (sym (choose-factorial y (r ∸ j)))) ⟩
    choose r j * ((choose x j * j !) * (choose y (r ∸ j) * (r ∸ j) !))
      ≡⟨ arrange (choose r j) (choose x j) (j !) (choose y (r ∸ j)) ((r ∸ j) !) ⟩
    (choose r j * (j ! * (r ∸ j) !)) * (choose x j * choose y (r ∸ j))
      ≡⟨ cong (_* (choose x j * choose y (r ∸ j))) (multinomial r j j≤r) ⟩
    r ! * (choose x j * choose y (r ∸ j)) ∎
    where
    arrange : ∀ c a f b g → c * ((a * f) * (b * g)) ≡ (c * (f * g)) * (a * b)
    arrange = solve-∀

-- (W)_t·(W − t + Q)_r = Σ_{j ≤ r} C(r, j)·(W)_{t + (r − j)}·(Q)_j.
transform : ∀ W Q t r →
  ff W t * ff ((W ∸ t) + Q) r ≡ upto (λ j → choose r j * (ff W (t + (r ∸ j)) * ff Q j)) r
transform W Q t r = begin
  ff W t * ff ((W ∸ t) + Q) r
    ≡⟨ cong (ff W t *_) (sym (trans (falling-vandermonde Q (W ∸ t) r) (cong (λ z → ff z r) (NP.+-comm Q (W ∸ t))))) ⟩
  ff W t * upto (λ j → choose r j * (ff Q j * ff (W ∸ t) (r ∸ j))) r
    ≡⟨ sym (upto-scale (ff W t) _ r) ⟩
  upto (λ j → ff W t * (choose r j * (ff Q j * ff (W ∸ t) (r ∸ j)))) r
    ≡⟨ upto-cong r (λ j _ → trans (arrange (ff W t) (choose r j) (ff Q j) (ff (W ∸ t) (r ∸ j)))
         (cong (λ z → choose r j * (z * ff Q j)) (sym (ff-split W t (r ∸ j))))) ⟩
  upto (λ j → choose r j * (ff W (t + (r ∸ j)) * ff Q j)) r ∎
  where
  open ≡-Reasoning
  arrange : ∀ p c q f → p * (c * (q * f)) ≡ c * ((p * f) * q)
  arrange = solve-∀
