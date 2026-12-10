{-# OPTIONS --safe --without-K #-}
-- The Gray map ℤ₄ⁿ → 𝔽₂²ⁿ is an isometry from Lee to Hamming distance.
--
-- On ℤ₄ the Gray map is 0 ↦ 00, 1 ↦ 01, 2 ↦ 11, 3 ↦ 10 (high bit, then
-- low bit ⊕ high bit). Lee weights are 0, 1, 2, 1. Results:
--   * the map is a bijection (`ungray-gray`, `gray-ungray`);
--   * Hamming weight of the image is Lee weight (`gray-weight`);
--   * d_H(φ(u), φ(v)) = d_L(u, v) = w_L(u − v) (`gray-isometry`),
--     although φ is not additive (`gray-not-linear`).
-- Consequently the Gray image of any ℤ₄-linear code has the distance
-- distribution of its Lee weights.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/InformationTheory/Coding/QuaternaryGray.lean,
--   `InformationTheory.quaternaryGrayMap`, `hammingNorm_quaternaryGrayMap`,
--   `hammingDist_quaternaryGrayMap`, `quaternaryLeeWeightElem`
--   (vectors as Vec; image as a vector of bit pairs).
-- Reference: A. R. Hammons, P. V. Kumar, A. R. Calderbank, N. J. A. Sloane,
-- P. Solé, "The ℤ₄-linearity of Kerdock, Preparata, Goethals, and related
-- codes", IEEE Trans. Inf. Theory 40 (1994), 301–319, §II.
module Lee.QuaternaryGray where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-assoc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; map; zipWith)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)

data Z4 : Set where
  0₄ 1₄ 2₄ 3₄ : Z4

_-₄_ : Z4 → Z4 → Z4
0₄ -₄ 0₄ = 0₄
0₄ -₄ 1₄ = 3₄
0₄ -₄ 2₄ = 2₄
0₄ -₄ 3₄ = 1₄
1₄ -₄ 0₄ = 1₄
1₄ -₄ 1₄ = 0₄
1₄ -₄ 2₄ = 3₄
1₄ -₄ 3₄ = 2₄
2₄ -₄ 0₄ = 2₄
2₄ -₄ 1₄ = 1₄
2₄ -₄ 2₄ = 0₄
2₄ -₄ 3₄ = 3₄
3₄ -₄ 0₄ = 3₄
3₄ -₄ 1₄ = 2₄
3₄ -₄ 2₄ = 1₄
3₄ -₄ 3₄ = 0₄

_+₄_ : Z4 → Z4 → Z4
x +₄ y = x -₄ (0₄ -₄ y)

lee : Z4 → ℕ
lee 0₄ = 0
lee 1₄ = 1
lee 2₄ = 2
lee 3₄ = 1

Pair : Set
Pair = Bool × Bool

gray : Z4 → Pair
gray 0₄ = false , false
gray 1₄ = false , true
gray 2₄ = true , true
gray 3₄ = true , false

ungray : Pair → Z4
ungray (false , false) = 0₄
ungray (false , true) = 1₄
ungray (true , true) = 2₄
ungray (true , false) = 3₄

ungray-gray : ∀ x → ungray (gray x) ≡ x
ungray-gray 0₄ = refl
ungray-gray 1₄ = refl
ungray-gray 2₄ = refl
ungray-gray 3₄ = refl

gray-ungray : ∀ p → gray (ungray p) ≡ p
gray-ungray (false , false) = refl
gray-ungray (false , true) = refl
gray-ungray (true , true) = refl
gray-ungray (true , false) = refl

bit : Bool → ℕ
bit true = 1
bit false = 0

-- Hamming weight and distance of bit pairs.
hw : Pair → ℕ
hw (a , b) = bit a + bit b

hd : Pair → Pair → ℕ
hd (a , b) (c , d) = bit (a xor c) + bit (b xor d)

gray-weight₁ : ∀ x → hw (gray x) ≡ lee x
gray-weight₁ 0₄ = refl
gray-weight₁ 1₄ = refl
gray-weight₁ 2₄ = refl
gray-weight₁ 3₄ = refl

gray-isometry₁ : ∀ x y → hd (gray x) (gray y) ≡ lee (x -₄ y)
gray-isometry₁ 0₄ 0₄ = refl
gray-isometry₁ 0₄ 1₄ = refl
gray-isometry₁ 0₄ 2₄ = refl
gray-isometry₁ 0₄ 3₄ = refl
gray-isometry₁ 1₄ 0₄ = refl
gray-isometry₁ 1₄ 1₄ = refl
gray-isometry₁ 1₄ 2₄ = refl
gray-isometry₁ 1₄ 3₄ = refl
gray-isometry₁ 2₄ 0₄ = refl
gray-isometry₁ 2₄ 1₄ = refl
gray-isometry₁ 2₄ 2₄ = refl
gray-isometry₁ 2₄ 3₄ = refl
gray-isometry₁ 3₄ 0₄ = refl
gray-isometry₁ 3₄ 1₄ = refl
gray-isometry₁ 3₄ 2₄ = refl
gray-isometry₁ 3₄ 3₄ = refl

------------------------------------------------------------------------
-- Vectors

sum : ∀ {n} → Vec ℕ n → ℕ
sum [] = 0
sum (x ∷ xs) = x + sum xs

leeWeight : ∀ {n} → Vec Z4 n → ℕ
leeWeight u = sum (map lee u)

leeDist : ∀ {n} → Vec Z4 n → Vec Z4 n → ℕ
leeDist u v = leeWeight (zipWith _-₄_ u v)

hammingWeight : ∀ {n} → Vec Pair n → ℕ
hammingWeight p = sum (map hw p)

hammingDist : ∀ {n} → Vec Pair n → Vec Pair n → ℕ
hammingDist p q = sum (zipWith hd p q)

gray-weight : ∀ {n} (u : Vec Z4 n) → hammingWeight (map gray u) ≡ leeWeight u
gray-weight [] = refl
gray-weight (x ∷ u) = cong₂ _+_ (gray-weight₁ x) (gray-weight u)

gray-isometry : ∀ {n} (u v : Vec Z4 n) → hammingDist (map gray u) (map gray v) ≡ leeDist u v
gray-isometry [] [] = refl
gray-isometry (x ∷ u) (y ∷ v) = cong₂ _+_ (gray-isometry₁ x y) (gray-isometry u v)

-- φ(1 + 1) = 11 ≠ 00 = φ(1) ⊕ φ(1).
gray-not-linear : ¬ (gray (1₄ +₄ 1₄) ≡ (false , false))
gray-not-linear ()
