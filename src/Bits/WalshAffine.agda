{-# OPTIONS --safe --without-K #-}
-- Walsh characters pulled back along affine maps of 𝔽₂-vector spaces.
--
-- An m × n matrix A over 𝔽₂ is a vector of m rows; A x has entries the dot
-- products ⟨aᵢ, x⟩ (`apply`), and Aᵀ u = ⨁_{uᵢ = 1} aᵢ (`transpose`).
-- Results:
--   * χ_u(x) = (−1)^⟨u, x⟩                         (`χ-dot`);
--   * χ_u(A x) = χ_{Aᵀu}(x)                        (`χ-linear`);
--   * χ_u(A x ⊕ r) = χ_u(r) · χ_{Aᵀu}(x)            (`χ-affine`).
-- So composing a function with x ↦ A x ⊕ r sends each character to a
-- signed character, which gives the Fourier expansion of the pullback.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Combinatorics/BooleanFunction/AffinePullback.lean,
--   `chi_affineMap`, `affineMap`, `pullbackSupport` (direct port; the
--   pullback support {j : Σ_{i∈S} A i j ≠ 0} is the vector Aᵀu here).
-- Reference: R. O'Donnell, Analysis of Boolean Functions, Cambridge
-- University Press (2014), §1.2 and Exercise 3.1.
open import Algebra.Bundles using (CommutativeRing)
module Bits.WalshAffine {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:*_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)
open import Bits.Walsh R using (Bits; sign; χ; χ-comm; χ-⊕; _⊕_)

dot : ∀ {n} → Bits n → Bits n → Bool
dot [] [] = false
dot (a ∷ as) (x ∷ xs) = (a ∧ x) xor dot as xs

Matrix : ℕ → ℕ → Set
Matrix m n = Vec (Bits n) m

apply : ∀ {m n} → Matrix m n → Bits n → Bits m
apply A x = map (λ row → dot row x) A

transpose : ∀ {m n} → Matrix m n → Bits m → Bits n
transpose {n = n} [] [] = replicate n false
transpose {n = n} (row ∷ A) (b ∷ u) = (if b then row else replicate n false) ⊕ transpose A u

private
  sign-xor : ∀ a b → sign (a xor b) ≈ sign a * sign b
  sign-xor false b = sym (*-identityˡ _)
  sign-xor true false = sym (*-identityʳ _)
  sign-xor true true = solve 0 (con (+ 1) := (:- con (+ 1)) :* (:- con (+ 1))) refl

χ-dot : ∀ {n} (u x : Bits n) → χ u x ≈ sign (dot u x)
χ-dot [] [] = refl
χ-dot (u ∷ us) (x ∷ xs) = trans (*-congˡ (χ-dot us xs)) (sym (sign-xor (u ∧ x) (dot us xs)))

χ-zeros : ∀ {n} (x : Bits n) → χ (replicate n false) x ≈ 1#
χ-zeros [] = refl
χ-zeros (x ∷ xs) = trans (*-identityˡ _) (χ-zeros xs)

-- Characters are multiplicative in the frequency.
χ-⊕ˡ : ∀ {n} (u v x : Bits n) → χ (u ⊕ v) x ≈ χ u x * χ v x
χ-⊕ˡ u v x = trans (χ-comm (u ⊕ v) x) (trans (χ-⊕ x u v) (*-cong (χ-comm x u) (χ-comm x v)))

private
  select : ∀ {n} b (row x : Bits n) → sign (b ∧ dot row x) ≈ χ (if b then row else replicate n false) x
  select true row x = sym (χ-dot row x)
  select false row x = sym (χ-zeros x)

χ-linear : ∀ {m n} (A : Matrix m n) (u : Bits m) (x : Bits n) → χ u (apply A x) ≈ χ (transpose A u) x
χ-linear [] [] x = sym (χ-zeros x)
χ-linear {n = n} (row ∷ A) (b ∷ u) x = begin
  sign (b ∧ dot row x) * χ u (apply A x)
    ≈⟨ *-cong (select b row x) (χ-linear A u x) ⟩
  χ (if b then row else replicate n false) x * χ (transpose A u) x
    ≈⟨ χ-⊕ˡ (if b then row else replicate n false) (transpose A u) x ⟨
  χ ((if b then row else replicate n false) ⊕ transpose A u) x  ∎

χ-affine : ∀ {m n} (A : Matrix m n) (r u : Bits m) (x : Bits n) →
  χ u (apply A x ⊕ r) ≈ χ u r * χ (transpose A u) x
χ-affine A r u x = trans (χ-⊕ u (apply A x) r) (trans (*-comm _ _) (*-congˡ (χ-linear A u x)))
