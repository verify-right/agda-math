{-# OPTIONS --safe --without-K #-}
-- Closed form of the Lee ball volume.
--
-- The volume V n r of `Lee.BallVolume` (integer points of ℤⁿ with
-- |x₁| + ⋯ + |xₙ| ≤ r, defined by slicing) equals
--   W n r = Σ_{j ≤ n} 2ʲ · C(n, j) · C(r, j)                   (`closed-form`).
-- Proof: W n 0 = W 0 r = 1, and W satisfies the Delannoy recurrence
-- (`W-delannoy`). Expanding C(n + 1, j) and C(r + 1, j) by Pascal's rule
-- leaves the cross term Σ_j 2ʲ C(n, j − 1) C(r, j − 1), which is
-- 2 · W n r after shifting j. Then V = W by double induction.
-- (2ʲ C(n, j) C(r, j) counts the points with exactly j nonzero
-- coordinates: choose them, their signs, and a composition of a value ≤ r
-- into j positive parts.)
-- Provenance: google-deepmind/formal-papers
--   e40841e338ca701766205118b02a9f4339ceef94 (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/LeeCode/Defs.lean (the source
--   defines `leeSphereVolume` by this closed form).
-- Reference: S. W. Golomb, L. R. Welch, "Perfect codes in the Lee metric
-- and the packing of polyominoes", SIAM J. Appl. Math. 18 (1970), 302–317.
module Lee.BallClosedForm where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Combinatorics.SubsetRank using (C; C-empty)
open import Lee.BallVolume using (V; V-zero; delannoy)

-- Σ_{j ≤ m} f j.
up : ℕ → (ℕ → ℕ) → ℕ
up zero f = f 0
up (suc m) f = up m f + f (suc m)

private
  up-cong : ∀ m {f g : ℕ → ℕ} → (∀ j → f j ≡ g j) → up m f ≡ up m g
  up-cong zero e = e 0
  up-cong (suc m) e = cong₂ _+_ (up-cong m e) (e (suc m))

  up-+ : ∀ m (f g : ℕ → ℕ) → up m (λ j → f j + g j) ≡ up m f + up m g
  up-+ zero f g = refl
  up-+ (suc m) f g = trans (cong (_+ (f (suc m) + g (suc m))) (up-+ m f g)) (shuffle (up m f) (up m g) _ _)
    where
    shuffle : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
    shuffle = solve-∀

  up-* : ∀ m k (f : ℕ → ℕ) → up m (λ j → k * f j) ≡ k * up m f
  up-* zero k f = refl
  up-* (suc m) k f = trans (cong (_+ k * f (suc m)) (up-* m k f)) (sym (*-distribˡ-+ k (up m f) _))

  up-shift : ∀ m (f : ℕ → ℕ) → up (suc m) f ≡ f 0 + up m (λ j → f (suc j))
  up-shift zero f = refl
  up-shift (suc m) f = trans (cong (_+ f (suc (suc m))) (up-shift m f)) (+-assoc (f 0) _ _)

term : ℕ → ℕ → ℕ → ℕ
term n r j = 2 ^ j * C n j * C r j

W : ℕ → ℕ → ℕ
W n r = up n (term n r)

private
  -- One more (zero) term does not change W.
  W-extend : ∀ n r → W n r ≡ up (suc n) (term n r)
  W-extend n r = sym (trans (cong (up n (term n r) +_) top) (+-identityʳ _))
    where
    top : term n r (suc n) ≡ 0
    top = trans (cong (λ c → 2 ^ suc n * c * C r (suc n)) (C-empty (n<1+n n))) (trans (cong (_* C r (suc n)) (*-zeroʳ (2 ^ suc n))) refl)

  W-shift : ∀ n r → W n r ≡ 1 + up n (λ i → term n r (suc i))
  W-shift n r = trans (W-extend n r) (up-shift n (term n r))

W-zero : ∀ n → W n 0 ≡ 1
W-zero n = trans (W-shift n 0) (trans (cong suc (up-cong n (λ i → *-zeroʳ (2 ^ suc i * C n (suc i))))) (cong suc (zeros n)))
  where
  zeros : ∀ m → up m (λ _ → 0) ≡ 0
  zeros zero = refl
  zeros (suc m) = trans (+-identityʳ _) (zeros m)

W-delannoy : ∀ n r → W (suc n) (suc r) ≡ W (suc n) r + W n (suc r) + W n r
W-delannoy n r = begin
  W (suc n) (suc r)
    ≡⟨ up-shift n (term (suc n) (suc r)) ⟩
  1 + up n (λ i → 2 ^ suc i * (a i + b i) * (c i + d i))
    ≡⟨ cong suc (trans (up-cong n (λ i → expand (2 ^ i) (a i) (b i) (c i) (d i)))
         (trans (up-+ n _ _) (cong₂ _+_ (trans (up-+ n _ _) (cong (_+ Y) (trans (up-+ n _ _) (cong (_+ X) (up-* n 2 (term n r)))))) refl))) ⟩
  1 + (2 * W n r + X + Y + Q)
    ≡⟨ cong (λ w → 1 + (2 * w + X + Y + Q)) (W-shift n r) ⟩
  1 + (2 * (1 + Q) + X + Y + Q)
    ≡⟨ arith X Y Q ⟩
  (1 + (X + Q)) + (1 + (Y + Q)) + (1 + Q)
    ≡⟨ sym (cong₂ (λ s t → s + t + (1 + Q))
         (cong suc (trans (up-cong n (λ i → dl (2 ^ suc i) (a i) (b i) (d i))) (up-+ n _ _)))
         (cong suc (trans (up-cong n (λ i → dr (2 ^ suc i) (b i) (c i) (d i))) (up-+ n _ _)))) ⟩
  (1 + up n (λ i → 2 ^ suc i * (a i + b i) * d i)) + (1 + up n (λ i → 2 ^ suc i * b i * (c i + d i))) + (1 + Q)
    ≡⟨ sym (cong₂ (λ s t → s + t + (1 + Q)) (up-shift n (term (suc n) r)) (trans (W-extend n (suc r)) (up-shift n (term n (suc r))))) ⟩
  W (suc n) r + W n (suc r) + (1 + Q)
    ≡⟨ cong (W (suc n) r + W n (suc r) +_) (sym (W-shift n r)) ⟩
  W (suc n) r + W n (suc r) + W n r ∎
  where
  open ≡-Reasoning
  a b c d : ℕ → ℕ
  a i = C n i
  b i = C n (suc i)
  c i = C r i
  d i = C r (suc i)
  X Y Q : ℕ
  X = up n (λ i → 2 ^ suc i * a i * d i)
  Y = up n (λ i → 2 ^ suc i * b i * c i)
  Q = up n (λ i → 2 ^ suc i * b i * d i)
  expand : ∀ p a b c d → 2 * p * (a + b) * (c + d) ≡ 2 * (p * a * c) + 2 * p * a * d + 2 * p * b * c + 2 * p * b * d
  expand = solve-∀
  dl : ∀ p a b d → p * (a + b) * d ≡ p * a * d + p * b * d
  dl = solve-∀
  dr : ∀ p b c d → p * b * (c + d) ≡ p * b * c + p * b * d
  dr = solve-∀
  arith : ∀ X Y Q → 1 + (2 * (1 + Q) + X + Y + Q) ≡ (1 + (X + Q)) + (1 + (Y + Q)) + (1 + Q)
  arith = solve-∀

closed-form : ∀ n r → V n r ≡ W n r
closed-form zero r = refl
closed-form (suc n) zero = trans (V-zero (suc n)) (sym (W-zero (suc n)))
closed-form (suc n) (suc r) = trans (delannoy n r)
  (trans (cong₂ (λ s t → s + t + V n r) (closed-form (suc n) r) (closed-form n (suc r)))
    (trans (cong (W (suc n) r + W n (suc r) +_) (closed-form n r)) (sym (W-delannoy n r))))
