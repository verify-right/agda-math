{-# OPTIONS --safe --without-K #-}
-- Dimension of binary Reed–Muller codes.
--
-- Messages of length k r m (`k`: k 0 m = 1, k (r+1) 0 = 1,
-- k (r+1) (m+1) = k (r+1) m + k r m) are encoded by the Plotkin recursion
-- (`encode`). The encoder is
--   * sound: every encoding lies in RM r m       (`sound`),
--   * complete: every codeword is an encoding    (`complete`),
--   * injective                                   (`injective`),
-- so RM r m is in bijection with Bits (k r m): |RM r m| = 2^(k r m), i.e.
-- dim RM(r, m) = k r m. With Pascal's rule, k r m = Σ_{i ≤ r} C(m, i)
-- (`k-binomial`).
-- Reference: MacWilliams–Sloane, Ch. 13 §3, Theorem 2 (dimension
-- Σ_{i≤r} C(m,i)); the codes are `Codes.ReedMuller.RM`.
module Codes.ReedMullerDimension where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; _++_)
open import Data.Vec.Properties using (++-injective)
open import Relation.Binary.PropositionalEquality
open import Bits.Xor using (Bits; _⊕_; zeros; ⊕-self; ⊕-assoc; ⊕-identityˡ)
open import Codes.ReedMuller using (L; ones; RM; repetition-zero; repetition-ones; full; plotkin)

k : ℕ → ℕ → ℕ
k zero m = 1
k (suc r) zero = 1
k (suc r) (suc m) = k (suc r) m + k r m

-- Split a message into its first a symbols and the rest.
split : ∀ {A : Set} a {b} → Vec A (a + b) → Vec A a × Vec A b
split zero w = [] , w
split (suc a) (x ∷ w) = let (u , v) = split a w in x ∷ u , v

split-++ : ∀ {A : Set} {a b} (x : Vec A a) (y : Vec A b) → split a (x ++ y) ≡ (x , y)
split-++ [] y = refl
split-++ (z ∷ x) y rewrite split-++ x y = refl

++-split : ∀ {A : Set} a {b} (w : Vec A (a + b)) → proj₁ (split a w) ++ proj₂ (split a w) ≡ w
++-split zero w = refl
++-split (suc a) (x ∷ w) = cong (x ∷_) (++-split a w)

encode : ∀ r m → Bits (k r m) → Bits (L m)
encode zero m (b ∷ []) = if b then ones else zeros
encode (suc r) zero w = w
encode (suc r) (suc m) w = let u = encode (suc r) m (proj₁ (split (k (suc r) m) w)) in
  u ++ (u ⊕ encode r m (proj₂ (split (k (suc r) m) w)))

sound : ∀ r m (w : Bits (k r m)) → RM r m (encode r m w)
sound zero m (true ∷ []) = repetition-ones
sound zero m (false ∷ []) = repetition-zero
sound (suc r) zero w = full w
sound (suc r) (suc m) w = plotkin (sound (suc r) m (proj₁ (split (k (suc r) m) w))) (sound r m (proj₂ (split (k (suc r) m) w)))

private
  -- u ⊕ (u ⊕ v) = v
  cancel : ∀ {n} (u v : Bits n) → u ⊕ (u ⊕ v) ≡ v
  cancel u v = trans (sym (⊕-assoc u u v)) (trans (cong (_⊕ v) (⊕-self u)) (⊕-identityˡ v))

complete : ∀ {r m c} → RM r m c → ∃ λ w → encode r m w ≡ c
complete {m = m} repetition-zero = false ∷ [] , refl
complete {m = m} repetition-ones = true ∷ [] , refl
complete (full w) = w , refl
complete {suc r} {suc m} (plotkin {u = u} {v} cu cv) with complete cu | complete cv
... | x , ex | y , ey = x ++ y , step
  where
  step : encode (suc r) (suc m) (x ++ y) ≡ u ++ (u ⊕ v)
  step rewrite split-++ x y | ex | ey = refl

private
  open import Codes.ReedMuller using (weight; weight-ones; L-pow)
  open import Data.Nat.Properties using (m^n≢0)
  open import Data.Empty using (⊥-elim)
  import Data.Nat.Base

  weight-zeros : ∀ n → weight (zeros {n}) ≡ 0
  weight-zeros zero = refl
  weight-zeros (suc n) = weight-zeros n

  ones≢zeros : ∀ m → ones {L m} ≢ zeros
  ones≢zeros m eq = Data.Nat.Base.≢-nonZero⁻¹ (2 Data.Nat.Base.^ m) {{m^n≢0 2 m}} (trans (sym (L-pow m)) (trans (sym (weight-ones (L m))) (trans (cong weight eq) (weight-zeros (L m)))))

injective : ∀ r m (a b : Bits (k r m)) → encode r m a ≡ encode r m b → a ≡ b
injective zero m (true ∷ []) (true ∷ []) _ = refl
injective zero m (false ∷ []) (false ∷ []) _ = refl
injective zero m (true ∷ []) (false ∷ []) eq = ⊥-elim (ones≢zeros m eq)
injective zero m (false ∷ []) (true ∷ []) eq = ⊥-elim (ones≢zeros m (sym eq))
injective (suc r) zero a b eq = eq
injective (suc r) (suc m) a b eq =
  trans (sym (++-split (k (suc r) m) a)) (trans (cong₂ _++_ xs ys) (++-split (k (suc r) m) b))
  where
  xa = proj₁ (split (k (suc r) m) a); ya = proj₂ (split (k (suc r) m) a)
  xb = proj₁ (split (k (suc r) m) b); yb = proj₂ (split (k (suc r) m) b)
  parts = ++-injective (encode (suc r) m xa) (encode (suc r) m xb) eq
  xs : xa ≡ xb
  xs = injective (suc r) m xa xb (proj₁ parts)
  ys : ya ≡ yb
  ys = injective r m ya yb (trans (sym (cancel (encode (suc r) m xa) (encode r m ya)))
    (trans (cong₂ _⊕_ (proj₁ parts) (proj₂ parts)) (cancel (encode (suc r) m xb) (encode r m yb))))

-- k r m = Σ_{i ≤ r} C(m, i).
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1]; nC1≡n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

binomials : ℕ → ℕ → ℕ
binomials zero m = 1
binomials (suc r) m = binomials r m + m C suc r

private
  binomials-zero : ∀ r → binomials r 0 ≡ 1
  binomials-zero zero = refl
  binomials-zero (suc r) = trans (cong (_+ 0) (binomials-zero r)) refl

  shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + d) + (b + c)
  shuffle = solve-∀

  shuffle₁ : ∀ m → 1 + suc m ≡ (1 + m) + 1
  shuffle₁ = solve-∀

  pascal : ∀ r m → binomials (suc r) (suc m) ≡ binomials (suc r) m + binomials r m
  pascal zero m = trans (cong (1 +_) (nC1≡n (suc m))) (trans (shuffle₁ m) (cong (λ t → (1 + t) + 1) (sym (nC1≡n m))))
  pascal (suc r) m = begin
    binomials (suc r) (suc m) + suc m C suc (suc r)
      ≡⟨ cong₂ _+_ (pascal r m) (sym (nCk+nC[k+1]≡[n+1]C[k+1] m (suc r))) ⟩
    (binomials (suc r) m + binomials r m) + (m C suc r + m C suc (suc r))
      ≡⟨ shuffle (binomials (suc r) m) (binomials r m) (m C suc r) (m C suc (suc r)) ⟩
    (binomials (suc r) m + m C suc (suc r)) + (binomials r m + m C suc r) ∎
    where open ≡-Reasoning

k-binomial : ∀ r m → k r m ≡ binomials r m
k-binomial zero m = refl
k-binomial (suc r) zero = sym (binomials-zero (suc r))
k-binomial (suc r) (suc m) = trans (cong₂ _+_ (k-binomial (suc r) m) (k-binomial r m)) (sym (pascal r m))
