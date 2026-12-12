{-# OPTIONS --safe --without-K #-}
-- RM(r, m) has exactly 2^dim(r, m) codewords, dim(r, m) = Σ_{i ≤ r} C(m, i).
--
-- `encode r m : Bits (dim r m) → Bits (2ᵐ)` follows the Plotkin recursion:
-- split the message into x₁ (dim(r+1, m) bits) and x₂ (dim(r, m) bits) and
-- output u ++ (u ⊕ v) with u, v their encodings. It is
--   * sound: every output is in RM(r, m)          (`sound`);
--   * complete: every codeword is an output       (`complete`);
--   * injective                                   (`injective`),
-- so RM(r, m) is in bijection with Bits (dim r m), and
-- `Codes.ReedMullerDimension.dim-binomial` gives the closed form.
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes,
-- Ch. 13 §3, Theorem 3.
module Codes.ReedMullerSize where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop)
open import Data.Vec.Properties using (take++drop≡id; ++-injectiveˡ; ++-injectiveʳ)
open import Relation.Binary.PropositionalEquality
open import Bits.Xor using (Bits; _⊕_; zeros; ⊕-assoc; ⊕-self; ⊕-identityˡ)
open import Codes.ReedMuller using (RM; L; L-pow; ones; weight; weight-ones; repetition-zero; repetition-ones; full; plotkin)
open import Codes.ReedMullerDimension using (dim)

encode : ∀ r m → Bits (dim r m) → Bits (L m)
encode zero m (b ∷ []) = if b then ones else zeros
encode (suc r) zero w = w
encode (suc r) (suc m) x = u ++ (u ⊕ v)
  where
  u = encode (suc r) m (take (dim (suc r) m) x)
  v = encode r m (drop (dim (suc r) m) x)

sound : ∀ r m x → RM r m (encode r m x)
sound zero m (true ∷ []) = repetition-ones
sound zero m (false ∷ []) = repetition-zero
sound (suc r) zero w = full w
sound (suc r) (suc m) x = plotkin (sound (suc r) m _) (sound r m _)

private
  take-++ : ∀ {A : Set} {k l} (xs : Vec A k) (ys : Vec A l) → take k (xs ++ ys) ≡ xs
  take-++ [] ys = refl
  take-++ (x ∷ xs) ys = cong (x ∷_) (take-++ xs ys)

  drop-++ : ∀ {A : Set} {k l} (xs : Vec A k) (ys : Vec A l) → drop k (xs ++ ys) ≡ ys
  drop-++ [] ys = refl
  drop-++ (x ∷ xs) ys = drop-++ xs ys

  -- u ⊕ (u ⊕ v) = v.
  cancel : ∀ {n} (u v : Bits n) → u ⊕ (u ⊕ v) ≡ v
  cancel u v = trans (sym (⊕-assoc u u v)) (trans (cong (_⊕ v) (⊕-self u)) (⊕-identityˡ v))

  weight-zeros : ∀ n → weight (zeros {n}) ≡ 0
  weight-zeros zero = refl
  weight-zeros (suc n) = weight-zeros n

  -- ones ≢ zeros at length L m ≥ 1.
  ones≢zeros : ∀ m → ones {L m} ≢ zeros
  ones≢zeros m eq = positive (trans (sym (weight-ones (L m))) (trans (cong weight eq) (weight-zeros (L m))))
    where
    positive : L m ≢ 0
    positive e = 2^m≢0 (trans (sym (L-pow m)) e)
      where
      open import Data.Nat.Properties using (m^n≢0)
      open import Data.Nat.Base using (_^_; NonZero)
      open import Relation.Nullary using (¬_)
      2^m≢0 : ¬ (2 ^ m ≡ 0)
      2^m≢0 h = Data.Nat.Base.≢-nonZero⁻¹ (2 ^ m) {{m^n≢0 2 m}} h
        where import Data.Nat.Base

complete : ∀ {r m w} → RM r m w → Σ (Bits (dim r m)) λ x → encode r m x ≡ w
complete repetition-zero = false ∷ [] , refl
complete repetition-ones = true ∷ [] , refl
complete (full w) = w , refl
complete (plotkin {r} {m} {u} {v} p q) = combine (complete p) (complete q)
  where
  combine : Σ (Bits (dim (suc r) m)) (λ x → encode (suc r) m x ≡ u) → Σ (Bits (dim r m)) (λ y → encode r m y ≡ v) →
    Σ (Bits (dim (suc r) (suc m))) λ z → encode (suc r) (suc m) z ≡ u ++ (u ⊕ v)
  combine (x , ex) (y , ey) = x ++ y ,
    cong₂ (λ a b → a ++ (a ⊕ b)) (trans (cong (encode (suc r) m) (take-++ x y)) ex) (trans (cong (encode r m) (drop-++ x y)) ey)

injective : ∀ r m x y → encode r m x ≡ encode r m y → x ≡ y
injective zero m (true ∷ []) (true ∷ []) _ = refl
injective zero m (false ∷ []) (false ∷ []) _ = refl
injective zero m (true ∷ []) (false ∷ []) eq = ⊥-elim (ones≢zeros m eq)
  where open import Data.Empty using (⊥-elim)
injective zero m (false ∷ []) (true ∷ []) eq = ⊥-elim (ones≢zeros m (sym eq))
  where open import Data.Empty using (⊥-elim)
injective (suc r) zero x y eq = eq
injective (suc r) (suc m) x y eq =
  trans (sym (take++drop≡id k x)) (trans (cong₂ _++_ same-take same-drop) (take++drop≡id k y))
  where
  k = dim (suc r) m
  u = encode (suc r) m (take k x)
  u′ = encode (suc r) m (take k y)
  v = encode r m (drop k x)
  v′ = encode r m (drop k y)
  eu : u ≡ u′
  eu = ++-injectiveˡ u u′ eq
  ev : v ≡ v′
  ev = trans (sym (cancel u v)) (trans (cong (u ⊕_) (++-injectiveʳ u u′ eq)) (trans (cong (λ a → a ⊕ (u′ ⊕ v′)) eu) (cancel u′ v′)))
  same-take = injective (suc r) m (take k x) (take k y) eu
  same-drop = injective r m (drop k x) (drop k y) ev
