{-# OPTIONS --safe --without-K #-}
-- Executable checks of the integer algorithms, by refl.
module Integer.Examples where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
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
