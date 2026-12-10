{-# OPTIONS --safe --without-K #-}
-- Walsh characters and the Walsh–Hadamard transform on 𝔽₂ⁿ, with values
-- in any commutative ring.
--
-- χ u x = (−1)^⟨u, x⟩ and W f u = Σₓ χ u x · f x (unnormalized). Results:
--   * orthogonality Σₓ χ u x · χ v x = δ u v, where δ u u = 2ⁿ and
--     δ u v = 0 for u ≠ v (`orthogonality`, `δ-diag`, `δ-off`);
--   * inversion W (W f) = 2ⁿ · f (`inversion`);
--   * Plancherel Σᵤ W f u · W g u = 2ⁿ · Σₓ f x · g x (`plancherel`);
--   * the XOR convolution (f ⋆ g) x = Σ_y f y · g (x ⊕ y) is mapped to the
--     pointwise product: W (f ⋆ g) = W f · W g (`convolution`);
--   * the inner-product function (−1)^⟨x, y⟩ on 𝔽₂ᵐ × 𝔽₂ᵐ has Walsh
--     coefficients 2ᵐ · (−1)^⟨a, b⟩, whose squares are all 2²ᵐ, so it is
--     bent (`inner-product-spectrum`, `inner-product-bent`).
-- Dividing by 2^(n/2) gives the normalized statements of the source,
-- which works over ℝ.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/Data/BitVec/GrayPopcountWalsh.lean,
--   namespace PaperLib.Data.BitVec.GrayPopcountWalsh: `walshCharacter`,
--   `walshCharacter_comm`, `sum_walshCharacter_mul`,
--   `booleanWalshTransform_involutive`, `booleanWalshTransform_plancherel`,
--   `booleanWalshTransform_convolution`, `exists_isBooleanBent_even`
--   (here the explicit spectrum of the witness).
--   (generalized from ℝ to commutative rings, without normalization).
-- Reference: R. O'Donnell, Analysis of Boolean Functions (2014), §1.2,
-- Theorem 1.5 and Plancherel's Theorem 1.17, arXiv:2105.10386.
open import Algebra.Bundles using (CommutativeRing)
module Bits.Walsh {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Bool.Properties using (∧-comm)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)

Bits : ℕ → Set
Bits = Vec Bool

------------------------------------------------------------------------
-- Summation over 𝔽₂ⁿ

Σ : ∀ {n} → (Bits n → Carrier) → Carrier
Σ {zero} f = f []
Σ {suc n} f = Σ (λ x → f (false ∷ x)) + Σ (λ x → f (true ∷ x))

Σ-cong : ∀ {n} {f g : Bits n → Carrier} → (∀ x → f x ≈ g x) → Σ f ≈ Σ g
Σ-cong {zero} e = e []
Σ-cong {suc n} e = +-cong (Σ-cong (λ x → e (false ∷ x))) (Σ-cong (λ x → e (true ∷ x)))

Σ-+ : ∀ {n} (f g : Bits n → Carrier) → Σ (λ x → f x + g x) ≈ Σ f + Σ g
Σ-+ {zero} f g = refl
Σ-+ {suc n} f g = trans (+-cong (Σ-+ {n} _ _) (Σ-+ {n} _ _))
  (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl _ _ _ _)

Σ-*ˡ : ∀ {n} a (f : Bits n → Carrier) → Σ (λ x → a * f x) ≈ a * Σ f
Σ-*ˡ {zero} a f = refl
Σ-*ˡ {suc n} a f = trans (+-cong (Σ-*ˡ {n} a _) (Σ-*ˡ {n} a _)) (sym (distribˡ a _ _))

Σ-swap : ∀ {m n} (f : Bits m → Bits n → Carrier) →
  Σ (λ x → Σ (λ y → f x y)) ≈ Σ (λ y → Σ (λ x → f x y))
Σ-swap {zero} f = refl
Σ-swap {suc m} {n} f = begin
  Σ (λ x → Σ (λ y → f (false ∷ x) y)) + Σ (λ x → Σ (λ y → f (true ∷ x) y))
    ≈⟨ +-cong (Σ-swap {m} {n} _) (Σ-swap {m} {n} _) ⟩
  Σ (λ y → Σ (λ x → f (false ∷ x) y)) + Σ (λ y → Σ (λ x → f (true ∷ x) y))
    ≈⟨ Σ-+ {n} _ _ ⟨
  Σ (λ y → Σ (λ x → f (false ∷ x) y) + Σ (λ x → f (true ∷ x) y))  ∎

------------------------------------------------------------------------
-- Characters

sign : Bool → Carrier
sign false = 1#
sign true = - 1#

χ : ∀ {n} → Bits n → Bits n → Carrier
χ [] [] = 1#
χ (u ∷ us) (x ∷ xs) = sign (u ∧ x) * χ us xs

χ-comm : ∀ {n} (u x : Bits n) → χ u x ≈ χ x u
χ-comm [] [] = refl
χ-comm (u ∷ us) (x ∷ xs) = *-cong (reflexive (P.cong sign (∧-comm u x))) (χ-comm us xs)

-- Σ over one coordinate of sign(b ∧ x)·sign(c ∧ x).
e : Bool → Bool → Carrier
e b c = sign (b ∧ false) * sign (c ∧ false) + sign (b ∧ true) * sign (c ∧ true)

δ : ∀ {n} → Bits n → Bits n → Carrier
δ [] [] = 1#
δ (u ∷ us) (v ∷ vs) = e u v * δ us vs

orthogonality : ∀ {n} (u v : Bits n) → Σ (λ x → χ u x * χ v x) ≈ δ u v
orthogonality [] [] = *-identityˡ 1#
orthogonality {suc n} (u ∷ us) (v ∷ vs) = begin
  Σ (λ x → (s u false * χ us x) * (s v false * χ vs x)) + Σ (λ x → (s u true * χ us x) * (s v true * χ vs x))
    ≈⟨ +-cong (Σ-cong {n} (λ x → regroup (s u false) (s v false) _ _)) (Σ-cong {n} (λ x → regroup (s u true) (s v true) _ _)) ⟩
  Σ (λ x → (s u false * s v false) * (χ us x * χ vs x)) + Σ (λ x → (s u true * s v true) * (χ us x * χ vs x))
    ≈⟨ +-cong (Σ-*ˡ {n} _ _) (Σ-*ˡ {n} _ _) ⟩
  (s u false * s v false) * Σ (λ x → χ us x * χ vs x) + (s u true * s v true) * Σ (λ x → χ us x * χ vs x)
    ≈⟨ distribʳ _ _ _ ⟨
  e u v * Σ (λ x → χ us x * χ vs x)
    ≈⟨ *-congˡ (orthogonality us vs) ⟩
  e u v * δ us vs  ∎
  where
  s : Bool → Bool → Carrier
  s b x = sign (b ∧ x)
  regroup : ∀ a b x y → (a * x) * (b * y) ≈ (a * b) * (x * y)
  regroup = solve 4 (λ a b x y → (a :* x) :* (b :* y) := (a :* b) :* (x :* y)) refl

two : Carrier
two = 1# + 1#

pow2 : ℕ → Carrier
pow2 zero = 1#
pow2 (suc n) = two * pow2 n

e-same : ∀ b → e b b ≈ two
e-same false = solve 0 (con (+ 1) :* con (+ 1) :+ con (+ 1) :* con (+ 1) := con (+ 1) :+ con (+ 1)) refl
e-same true = solve 0 (con (+ 1) :* con (+ 1) :+ (:- con (+ 1)) :* (:- con (+ 1)) := con (+ 1) :+ con (+ 1)) refl

e-diff : ∀ {b c} → ¬ b P.≡ c → e b c ≈ 0#
e-diff {false} {false} ne = ⊥-elim (ne P.refl)
e-diff {true} {true} ne = ⊥-elim (ne P.refl)
e-diff {false} {true} _ = solve 0 (con (+ 1) :* con (+ 1) :+ con (+ 1) :* (:- con (+ 1)) := con (+ 0)) refl
e-diff {true} {false} _ = solve 0 (con (+ 1) :* con (+ 1) :+ (:- con (+ 1)) :* con (+ 1) := con (+ 0)) refl

δ-diag : ∀ {n} (u : Bits n) → δ u u ≈ pow2 n
δ-diag [] = refl
δ-diag (u ∷ us) = *-cong (e-same u) (δ-diag us)

δ-off : ∀ {n} {u v : Bits n} → ¬ u P.≡ v → δ u v ≈ 0#
δ-off {u = []} {[]} ne = ⊥-elim (ne P.refl)
δ-off {u = u ∷ us} {v ∷ vs} ne with Data.Bool.Properties._≟_ u v
... | Relation.Nullary.yes P.refl = trans (*-congˡ (δ-off (λ eq → ne (P.cong (u ∷_) eq)))) (zeroʳ _)
... | Relation.Nullary.no u≢v = trans (*-congʳ (e-diff u≢v)) (zeroˡ _)

-- Summing against δ x picks out the value at x.
pick : ∀ {n} (x : Bits n) (g : Bits n → Carrier) → Σ (λ y → δ x y * g y) ≈ pow2 n * g x
pick [] g = refl
pick {suc n} (b ∷ xs) g = begin
  Σ (λ y → (e b false * δ xs y) * g (false ∷ y)) + Σ (λ y → (e b true * δ xs y) * g (true ∷ y))
    ≈⟨ +-cong (Σ-cong {n} (λ y → *-assoc _ _ _)) (Σ-cong {n} (λ y → *-assoc _ _ _)) ⟩
  Σ (λ y → e b false * (δ xs y * g (false ∷ y))) + Σ (λ y → e b true * (δ xs y * g (true ∷ y)))
    ≈⟨ +-cong (Σ-*ˡ {n} _ _) (Σ-*ˡ {n} _ _) ⟩
  e b false * Σ (λ y → δ xs y * g (false ∷ y)) + e b true * Σ (λ y → δ xs y * g (true ∷ y))
    ≈⟨ +-cong (*-congˡ (pick xs _)) (*-congˡ (pick xs _)) ⟩
  e b false * (pow2 n * g (false ∷ xs)) + e b true * (pow2 n * g (true ∷ xs))
    ≈⟨ select b ⟩
  pow2 (suc n) * g (b ∷ xs)  ∎
  where
  select : ∀ b → e b false * (pow2 n * g (false ∷ xs)) + e b true * (pow2 n * g (true ∷ xs)) ≈ pow2 (suc n) * g (b ∷ xs)
  select false = trans (+-cong (*-congʳ (e-same false)) (*-congʳ (e-diff {false} {true} λ ())))
    (solve 4 (λ t p a b → t :* (p :* a) :+ con (+ 0) :* (p :* b) := t :* p :* a) refl two (pow2 n) _ _)
  select true = trans (+-cong (*-congʳ (e-diff {true} {false} λ ())) (*-congʳ (e-same true)))
    (solve 4 (λ t p a b → con (+ 0) :* (p :* b) :+ t :* (p :* a) := t :* p :* a) refl two (pow2 n) _ _)

------------------------------------------------------------------------
-- The transform

W : ∀ {n} → (Bits n → Carrier) → Bits n → Carrier
W f u = Σ (λ x → χ u x * f x)

-- Σᵤ χ u x · χ u y = δ x y.
dual-orthogonality : ∀ {n} (x y : Bits n) → Σ (λ u → χ u x * χ u y) ≈ δ x y
dual-orthogonality x y = trans (Σ-cong (λ u → *-cong (χ-comm u x) (χ-comm u y))) (orthogonality x y)

inversion : ∀ {n} (f : Bits n → Carrier) (x : Bits n) → W (W f) x ≈ pow2 n * f x
inversion {n} f x = begin
  Σ (λ u → χ x u * Σ (λ y → χ u y * f y))
    ≈⟨ Σ-cong {n} (λ u → sym (Σ-*ˡ {n} _ _)) ⟩
  Σ (λ u → Σ (λ y → χ x u * (χ u y * f y)))
    ≈⟨ Σ-swap {n} {n} _ ⟩
  Σ (λ y → Σ (λ u → χ x u * (χ u y * f y)))
    ≈⟨ Σ-cong {n} (λ y → Σ-cong {n} (λ u → trans (sym (*-assoc _ _ _)) (*-congʳ (*-congʳ (χ-comm x u))))) ⟩
  Σ (λ y → Σ (λ u → (χ u x * χ u y) * f y))
    ≈⟨ Σ-cong {n} (λ y → Σ-cong {n} (λ u → *-comm _ _)) ⟩
  Σ (λ y → Σ (λ u → f y * (χ u x * χ u y)))
    ≈⟨ Σ-cong {n} (λ y → trans (Σ-*ˡ {n} _ _) (trans (*-congˡ (dual-orthogonality x y)) (*-comm _ _))) ⟩
  Σ (λ y → δ x y * f y)
    ≈⟨ pick x f ⟩
  pow2 n * f x  ∎

plancherel : ∀ {n} (f g : Bits n → Carrier) → Σ (λ u → W f u * W g u) ≈ pow2 n * Σ (λ x → f x * g x)
plancherel {n} f g = begin
  Σ (λ u → W f u * W g u)
    ≈⟨ Σ-cong {n} (λ u → trans (*-comm _ _) (sym (Σ-*ˡ {n} _ _))) ⟩
  Σ (λ u → Σ (λ x → W g u * (χ u x * f x)))
    ≈⟨ Σ-swap {n} {n} _ ⟩
  Σ (λ x → Σ (λ u → W g u * (χ u x * f x)))
    ≈⟨ Σ-cong {n} (λ x → Σ-cong {n} (λ u → trans (*-comm _ _) (*-assoc _ _ _))) ⟩
  Σ (λ x → Σ (λ u → χ u x * (f x * W g u)))
    ≈⟨ Σ-cong {n} (λ x → Σ-cong {n} (λ u → *-congˡ (*-comm _ _))) ⟩
  Σ (λ x → Σ (λ u → χ u x * (W g u * f x)))
    ≈⟨ Σ-cong {n} (λ x → Σ-cong {n} (λ u → trans (sym (*-assoc _ _ _)) (*-congʳ (*-congʳ (χ-comm u x))))) ⟩
  Σ (λ x → Σ (λ u → (χ x u * W g u) * f x))
    ≈⟨ Σ-cong {n} (λ x → trans (Σ-cong {n} (λ u → *-comm _ _)) (Σ-*ˡ {n} _ _)) ⟩
  Σ (λ x → f x * W (W g) x)
    ≈⟨ Σ-cong {n} (λ x → *-congˡ (inversion g x)) ⟩
  Σ (λ x → f x * (pow2 n * g x))
    ≈⟨ Σ-cong {n} (λ x → solve 3 (λ a p b → a :* (p :* b) := p :* (a :* b)) refl _ _ _) ⟩
  Σ (λ x → pow2 n * (f x * g x))
    ≈⟨ Σ-*ˡ {n} _ _ ⟩
  pow2 n * Σ (λ x → f x * g x)  ∎

------------------------------------------------------------------------
-- XOR convolution

_⊕_ : ∀ {n} → Bits n → Bits n → Bits n
_⊕_ = zipWith _xor_

⊕-cancel : ∀ {n} (x y : Bits n) → (x ⊕ y) ⊕ y P.≡ x
⊕-cancel [] [] = P.refl
⊕-cancel (false ∷ xs) (false ∷ ys) = P.cong (false ∷_) (⊕-cancel xs ys)
⊕-cancel (false ∷ xs) (true ∷ ys) = P.cong (false ∷_) (⊕-cancel xs ys)
⊕-cancel (true ∷ xs) (false ∷ ys) = P.cong (true ∷_) (⊕-cancel xs ys)
⊕-cancel (true ∷ xs) (true ∷ ys) = P.cong (true ∷_) (⊕-cancel xs ys)

-- Σ is invariant under translation.
Σ-translate : ∀ {n} (h : Bits n → Carrier) y → Σ (λ x → h (x ⊕ y)) ≈ Σ h
Σ-translate {zero} h [] = refl
Σ-translate {suc n} h (false ∷ ys) = +-cong (Σ-translate {n} _ ys) (Σ-translate {n} _ ys)
Σ-translate {suc n} h (true ∷ ys) = trans (+-cong (Σ-translate {n} _ ys) (Σ-translate {n} _ ys)) (+-comm _ _)

private
  sign-xor : ∀ u a b → sign (u ∧ (a xor b)) ≈ sign (u ∧ a) * sign (u ∧ b)
  sign-xor false a b = sym (*-identityˡ 1#)
  sign-xor true false false = sym (*-identityˡ 1#)
  sign-xor true false true = sym (*-identityˡ _)
  sign-xor true true false = sym (*-identityʳ _)
  sign-xor true true true = solve 0 (con (+ 1) := (:- con (+ 1)) :* (:- con (+ 1))) refl

χ-⊕ : ∀ {n} (u x y : Bits n) → χ u (x ⊕ y) ≈ χ u x * χ u y
χ-⊕ [] [] [] = sym (*-identityˡ 1#)
χ-⊕ (u ∷ us) (x ∷ xs) (y ∷ ys) = trans (*-cong (sign-xor u x y) (χ-⊕ us xs ys))
  (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl _ _ _ _)

_⋆_ : ∀ {n} → (Bits n → Carrier) → (Bits n → Carrier) → Bits n → Carrier
(f ⋆ g) x = Σ (λ y → f y * g (x ⊕ y))

convolution : ∀ {n} (f g : Bits n → Carrier) u → W (f ⋆ g) u ≈ W f u * W g u
convolution {n} f g u = begin
  Σ (λ x → χ u x * Σ (λ y → f y * g (x ⊕ y)))
    ≈⟨ Σ-cong {n} (λ x → sym (Σ-*ˡ {n} _ _)) ⟩
  Σ (λ x → Σ (λ y → χ u x * (f y * g (x ⊕ y))))
    ≈⟨ Σ-swap {n} {n} _ ⟩
  Σ (λ y → Σ (λ x → χ u x * (f y * g (x ⊕ y))))
    ≈⟨ Σ-cong {n} (λ y → inner y) ⟩
  Σ (λ y → (χ u y * f y) * W g u)
    ≈⟨ Σ-cong {n} (λ y → *-comm _ _) ⟩
  Σ (λ y → W g u * (χ u y * f y))
    ≈⟨ Σ-*ˡ {n} _ _ ⟩
  W g u * W f u
    ≈⟨ *-comm _ _ ⟩
  W f u * W g u  ∎
  where
  inner : ∀ y → Σ (λ x → χ u x * (f y * g (x ⊕ y))) ≈ (χ u y * f y) * W g u
  inner y = begin
    Σ (λ x → χ u x * (f y * g (x ⊕ y)))
      ≈⟨ Σ-translate {n} (λ x → χ u x * (f y * g (x ⊕ y))) y ⟨
    Σ (λ x → χ u (x ⊕ y) * (f y * g ((x ⊕ y) ⊕ y)))
      ≈⟨ Σ-cong {n} (λ x → *-cong (χ-⊕ u x y) (*-congˡ (reflexive (P.cong g (⊕-cancel x y))))) ⟩
    Σ (λ x → (χ u x * χ u y) * (f y * g x))
      ≈⟨ Σ-cong {n} (λ x → solve 4 (λ a b c d → (a :* b) :* (c :* d) := (b :* c) :* (a :* d)) refl _ _ _ _) ⟩
    Σ (λ x → (χ u y * f y) * (χ u x * g x))
      ≈⟨ Σ-*ˡ {n} _ _ ⟩
    (χ u y * f y) * W g u  ∎

------------------------------------------------------------------------
-- The inner-product bent function

sign-sq : ∀ b → sign b * sign b ≈ 1#
sign-sq false = *-identityˡ 1#
sign-sq true = solve 0 ((:- con (+ 1)) :* (:- con (+ 1)) := con (+ 1)) refl

χ-sq : ∀ {n} (u x : Bits n) → χ u x * χ u x ≈ 1#
χ-sq [] [] = *-identityˡ 1#
χ-sq (u ∷ us) (x ∷ xs) = begin
  (sign (u ∧ x) * χ us xs) * (sign (u ∧ x) * χ us xs)
    ≈⟨ solve 2 (λ s c → (s :* c) :* (s :* c) := (s :* s) :* (c :* c)) refl _ _ ⟩
  (sign (u ∧ x) * sign (u ∧ x)) * (χ us xs * χ us xs)
    ≈⟨ *-cong (sign-sq (u ∧ x)) (χ-sq us xs) ⟩
  1# * 1#
    ≈⟨ *-identityˡ 1# ⟩
  1#  ∎

inner-product-spectrum : ∀ {m} (a b : Bits m) →
  Σ (λ x → Σ (λ y → (χ a x * χ b y) * χ x y)) ≈ pow2 m * χ a b
inner-product-spectrum {m} a b = begin
  Σ (λ x → Σ (λ y → (χ a x * χ b y) * χ x y))
    ≈⟨ Σ-cong {m} (λ x → Σ-cong {m} (λ y → trans (*-assoc _ _ _) (*-congˡ (*-congˡ (χ-comm x y))))) ⟩
  Σ (λ x → Σ (λ y → χ a x * (χ b y * χ y x)))
    ≈⟨ Σ-cong {m} (λ x → Σ-*ˡ {m} _ _) ⟩
  Σ (λ x → χ a x * Σ (λ y → χ b y * χ y x))
    ≈⟨ Σ-cong {m} (λ x → *-congˡ (trans (Σ-cong {m} (λ y → *-congʳ (χ-comm b y))) (dual-orthogonality b x))) ⟩
  Σ (λ x → χ a x * δ b x)
    ≈⟨ Σ-cong {m} (λ x → trans (*-comm _ _) (*-congˡ (χ-comm a x))) ⟩
  Σ (λ x → δ b x * χ x a)
    ≈⟨ pick b (λ x → χ x a) ⟩
  pow2 m * χ b a
    ≈⟨ *-congˡ (χ-comm b a) ⟩
  pow2 m * χ a b  ∎

inner-product-bent : ∀ {m} (a b : Bits m) →
  let c = Σ (λ x → Σ (λ y → (χ a x * χ b y) * χ x y)) in c * c ≈ pow2 m * pow2 m
inner-product-bent {m} a b = begin
  _ ≈⟨ *-cong (inner-product-spectrum a b) (inner-product-spectrum a b) ⟩
  (pow2 m * χ a b) * (pow2 m * χ a b)
    ≈⟨ solve 2 (λ p c → (p :* c) :* (p :* c) := (p :* p) :* (c :* c)) refl _ _ ⟩
  (pow2 m * pow2 m) * (χ a b * χ a b)
    ≈⟨ *-congˡ (χ-sq a b) ⟩
  (pow2 m * pow2 m) * 1#
    ≈⟨ *-identityʳ _ ⟩
  pow2 m * pow2 m  ∎
