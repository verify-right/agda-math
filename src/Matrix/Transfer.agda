{-# OPTIONS --safe --without-K #-}
-- Transfer matrices over a finite alphabet and a commutative semiring.
--
-- For a weight T : A × A → R on consecutive letters (the transfer matrix),
-- the weight of a word a, c₁, …, c_m, b is the product of T along it
-- (`chain`). Summing over the m inner letters gives the (a, b) entry of
-- T^(m+1) (`paths`), and summing closed words gives the trace
-- (`cycles`): Σ_{cyclic words of length m+1} Π T = tr T^(m+1).
-- For A = Bool and T(a, b) = U^[b]·V^[a ∧ b], a cyclic word x has weight
-- U^|x| V^(#i : xᵢ = x_{i+1} = 1), so tr T^m with T = [[1, U], [1, UV]] is
-- the cycle enumerator P_cycle(m) of ePrint 2025/2180's permutation
-- overlap enumerator (the 2×2 case lives in `Matrix.TwoByTwo`).
-- Reference: Stanley, *Enumerative Combinatorics I*, 2nd ed., §4.7
-- (transfer-matrix method, Theorem 4.7.1).
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.List.Base using (List)
module Matrix.Transfer {c ℓ} (R : CommutativeSemiring c ℓ)
  {A : Set} (letters : List A) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid

-- Σ over the alphabet.
over : List A → (A → Carrier) → Carrier
over [] f = 0#
over (a ∷ as) f = f a + over as f

Σ : (A → Carrier) → Carrier
Σ = over letters

-- Σ over words of length m.
Σʷ : ∀ m → (Vec A m → Carrier) → Carrier
Σʷ zero f = f []
Σʷ (suc m) f = Σ (λ a → Σʷ m (λ w → f (a ∷ w)))

Σ-cong : ∀ {f g : A → Carrier} → (∀ a → f a ≈ g a) → Σ f ≈ Σ g
Σ-cong {f} {g} e = go letters
  where
  go : ∀ as → over as f ≈ over as g
  go [] = refl
  go (a ∷ as) = +-cong (e a) (go as)

Σ-scale : ∀ x (f : A → Carrier) → Σ (λ a → x * f a) ≈ x * Σ f
Σ-scale x f = go letters
  where
  go : ∀ as → over as (λ a → x * f a) ≈ x * over as f
  go [] = sym (zeroʳ x)
  go (a ∷ as) = trans (+-cong refl (go as)) (sym (distribˡ x (f a) _))

Σʷ-cong : ∀ m {f g : Vec A m → Carrier} → (∀ w → f w ≈ g w) → Σʷ m f ≈ Σʷ m g
Σʷ-cong zero e = e []
Σʷ-cong (suc m) e = Σ-cong (λ a → Σʷ-cong m (λ w → e (a ∷ w)))

Σʷ-scale : ∀ m x (f : Vec A m → Carrier) → Σʷ m (λ w → x * f w) ≈ x * Σʷ m f
Σʷ-scale zero x f = refl
Σʷ-scale (suc m) x f = trans (Σ-cong (λ a → Σʷ-scale m x (λ w → f (a ∷ w)))) (Σ-scale x _)

module _ (T : A → A → Carrier) where

  -- Entries of T^(m+1).
  power : ℕ → A → A → Carrier
  power zero a b = T a b
  power (suc m) a b = Σ (λ c → T a c * power m c b)

  -- Weight of a, w₁, …, w_m, b.
  chain : ∀ {m} → A → Vec A m → A → Carrier
  chain a [] b = T a b
  chain a (c ∷ w) b = T a c * chain c w b

  paths : ∀ m a b → Σʷ m (λ w → chain a w b) ≈ power m a b
  paths zero a b = refl
  paths (suc m) a b = Σ-cong (λ c → trans (Σʷ-scale m (T a c) (λ w → chain c w b)) (*-cong refl (paths m c b)))

  -- Closed words a, w₁, …, w_m (then back to a).
  cycles : ∀ m → Σ (λ a → Σʷ m (λ w → chain a w a)) ≈ Σ (λ a → power m a a)
  cycles m = Σ-cong (λ a → paths m a a)
