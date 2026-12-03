{-# OPTIONS --safe --without-K #-}
-- Executable checks of the integer algorithms, by refl.
module Integer.Examples where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Product.Base using (_,′_)
import Data.Fin.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Integer.Bezout

-- gcd(12, -18) = 6 = s·12 + t·(-18) with s·2 + t·(-3) = 1.
b : Bezout (+ 12) -[1+ 17 ]
b = bezout-of (+ 12) -[1+ 17 ]

gcd-12-18 : Bezout.gcd b ≡ 6
gcd-12-18 = refl

cofactors : Bezout.a′ b ≡ + 2
cofactors = refl

cofactors′ : Bezout.b′ b ≡ -[1+ 2 ]
cofactors′ = refl

coefficients : Bezout.s b ≡ -[1+ 0 ]
coefficients = refl

coefficients′ : Bezout.t b ≡ -[1+ 0 ]
coefficients′ = refl

open import Data.Fin.Base using (Fin; zero; suc)
open import Integer.Smith

-- Matrices are listed by rows.
private
  1′ 2′ : Fin 3
  1′ = suc zero
  2′ = suc (suc zero)

-- The 3×3 example of the Wikipedia article "Smith normal form":
-- [[2, 4, 4], [-6, 6, 12], [10, -4, -16]] has invariant factors 2, 6, 12.
W : Fin 3 → Fin 3 → ℤ
W zero zero = + 2
W zero (suc zero) = + 4
W zero (suc (suc zero)) = + 4
W (suc zero) zero = -[1+ 5 ]
W (suc zero) (suc zero) = + 6
W (suc zero) (suc (suc zero)) = + 12
W (suc (suc zero)) zero = + 10
W (suc (suc zero)) (suc zero) = -[1+ 3 ]
W (suc (suc zero)) (suc (suc zero)) = -[1+ 15 ]

W-diagonal : (D (smith W) zero zero ,′ D (smith W) 1′ 1′ ,′ D (smith W) 2′ 2′) ≡ (+ 2 ,′ + 6 ,′ + 12)
W-diagonal = refl

W-off : (D (smith W) zero 1′ ,′ D (smith W) 1′ 2′ ,′ D (smith W) 2′ zero) ≡ (+ 0 ,′ + 0 ,′ + 0)
W-off = refl

-- diag(2, 3) is not in Smith form: 2 ∤ 3. Its Smith form is diag(1, 6).
T : Fin 2 → Fin 2 → ℤ
T zero zero = + 2
T zero (suc zero) = + 0
T (suc zero) zero = + 0
T (suc zero) (suc zero) = + 3

T-diagonal : (D (smith T) zero zero ,′ D (smith T) (suc zero) (suc zero)) ≡ (+ 1 ,′ + 6)
T-diagonal = refl

-- A rectangular matrix of rank one: [[2, 4, 6], [4, 8, 12]] ~ [[2, 0, 0], [0, 0, 0]].
K : Fin 2 → Fin 3 → ℤ
K zero j = + 2 ℤ.* (+ 1 ℤ.+ + Data.Fin.Base.toℕ j)
K (suc zero) j = + 4 ℤ.* (+ 1 ℤ.+ + Data.Fin.Base.toℕ j)

K-form : (D (smith K) zero zero ,′ D (smith K) (suc zero) 1′ ,′ D (smith K) (suc zero) 2′ ,′ D (smith K) zero 2′)
  ≡ (+ 2 ,′ + 0 ,′ + 0 ,′ + 0)
K-form = refl

-- A singular square matrix: [[4, 6], [6, 9]] ~ diag(1, 0).
S : Fin 2 → Fin 2 → ℤ
S zero zero = + 4
S zero (suc zero) = + 6
S (suc zero) zero = + 6
S (suc zero) (suc zero) = + 9

S-diagonal : (D (smith S) zero zero ,′ D (smith S) (suc zero) (suc zero)) ≡ (+ 1 ,′ + 0)
S-diagonal = refl

-- The zero matrix is its own Smith form.
Z-form : D (smith (λ (i : Fin 2) (j : Fin 3) → + 0)) (suc zero) 2′ ≡ + 0
Z-form = refl

open import Integer.Hermite using (hermite; H)

-- Hermite normal forms; expected values from an independent Python reference.
-- W ↦ [[2, 4, 4], [0, 6, 0], [0, 0, 12]] (full rank).
W-hermite : (H (hermite W) zero 1′ ,′ H (hermite W) zero 2′ ,′ H (hermite W) 1′ 1′ ,′ H (hermite W) 1′ 2′ ,′ H (hermite W) 2′ 2′ ,′ H (hermite W) 2′ zero)
  ≡ (+ 4 ,′ + 4 ,′ + 6 ,′ + 0 ,′ + 12 ,′ + 0)
W-hermite = refl

-- [[2, 3], [4, 5]] ↦ [[2, 0], [0, 1]]: the entry 3 above the pivot 1 is reduced to 0.
Q : Fin 2 → Fin 2 → ℤ
Q zero zero = + 2
Q zero (suc zero) = + 3
Q (suc zero) zero = + 4
Q (suc zero) (suc zero) = + 5

Q-hermite : (H (hermite Q) zero zero ,′ H (hermite Q) zero (suc zero) ,′ H (hermite Q) (suc zero) zero ,′ H (hermite Q) (suc zero) (suc zero))
  ≡ (+ 2 ,′ + 0 ,′ + 0 ,′ + 1)
Q-hermite = refl

-- Singular: [[4, 6], [6, 9]] ↦ [[2, 3], [0, 0]].
S-hermite : (H (hermite S) zero zero ,′ H (hermite S) zero (suc zero) ,′ H (hermite S) (suc zero) zero ,′ H (hermite S) (suc zero) (suc zero))
  ≡ (+ 2 ,′ + 3 ,′ + 0 ,′ + 0)
S-hermite = refl

-- Rectangular with a zero first column: [[0, 3, 1], [0, 6, 4]] ↦ [[0, 3, 1], [0, 0, 2]].
P : Fin 2 → Fin 3 → ℤ
P zero zero = + 0
P zero (suc zero) = + 3
P zero (suc (suc zero)) = + 1
P (suc zero) zero = + 0
P (suc zero) (suc zero) = + 6
P (suc zero) (suc (suc zero)) = + 4

P-hermite : (H (hermite P) zero 1′ ,′ H (hermite P) zero 2′ ,′ H (hermite P) (suc zero) 1′ ,′ H (hermite P) (suc zero) 2′)
  ≡ (+ 3 ,′ + 1 ,′ + 0 ,′ + 2)
P-hermite = refl

-- Rank one, 2×3: [[2, 4, 6], [4, 8, 12]] ↦ [[2, 4, 6], [0, 0, 0]].
K-hermite : (H (hermite K) zero 2′ ,′ H (hermite K) (suc zero) 1′ ,′ H (hermite K) (suc zero) 2′) ≡ (+ 6 ,′ + 0 ,′ + 0)
K-hermite = refl

open import Data.List.Base using (length; map; _∷_; [])
open import Integer.Kernel using (kernel; vector)

-- Kernel vectors: none for the full-rank W, one for the singular S,
-- two for the rank-one 2×3 matrix K.
kernel-sizes : (length (kernel W) ,′ length (kernel S) ,′ length (kernel K)) ≡ (0 ,′ 1 ,′ 2)
kernel-sizes = refl

-- (-3, 2) spans the kernel of [[4, 6], [6, 9]].
S-kernel : map (λ v → vector v zero ,′ vector v (suc zero)) (kernel S) ≡ (-[1+ 2 ] ,′ + 2) ∷ []
S-kernel = refl
