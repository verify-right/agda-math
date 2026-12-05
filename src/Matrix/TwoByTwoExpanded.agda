{-# OPTIONS --safe --without-K #-}
-- The entrywise polynomial identities behind `Matrix.TwoByTwo`, proved by
-- the integer-coefficient ring solver `Ring.IntegerSolver`.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.TwoByTwoExpanded {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; con)
import Data.Integer.Base as ℤ

e-cyc : ∀ a b c d e f g h → ((a * e + b * g) + (c * f + d * h)) ≈ ((e * a + f * c) + (g * b + h * d))
e-cyc a b c d e f g h = solve 8 (λ a b c d e f g h → ((a :* e :+ b :* g) :+ (c :* f :+ d :* h)) := ((e :* a :+ f :* c) :+ (g :* b :+ h :* d))) refl a b c d e f g h

e-det : ∀ a b c d e f g h → ((a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g)) ≈ (a * d - b * c) * (e * h - f * g)
e-det a b c d e f g h = solve 8 (λ a b c d e f g h → ((a :* e :+ b :* g) :* (c :* f :+ d :* h) :- (a :* f :+ b :* h) :* (c :* e :+ d :* g)) := (a :* d :- b :* c) :* (e :* h :- f :* g)) refl a b c d e f g h

e-sq : ∀ a b c d → (a + d) * (a + d) - ((a * a + b * c) + (c * b + d * d)) ≈ (a * d - b * c) + (a * d - b * c)
e-sq a b c d = solve 4 (λ a b c d → (a :+ d) :* (a :+ d) :- ((a :* a :+ b :* c) :+ (c :* b :+ d :* d)) := (a :* d :- b :* c) :+ (a :* d :- b :* c)) refl a b c d

ch0 : ∀ a b c d → (a * a + b * c) - (a + d) * a + (a * d - b * c) ≈ 0#
ch0 a b c d = solve 4 (λ a b c d → (a :* a :+ b :* c) :- (a :+ d) :* a :+ (a :* d :- b :* c) := con (ℤ.+ 0)) refl a b c d

ch1 : ∀ a b c d → (a * b + b * d) - (a + d) * b ≈ 0#
ch1 a b c d = solve 4 (λ a b c d → (a :* b :+ b :* d) :- (a :+ d) :* b := con (ℤ.+ 0)) refl a b c d

ch2 : ∀ a b c d → (c * a + d * c) - (a + d) * c ≈ 0#
ch2 a b c d = solve 4 (λ a b c d → (c :* a :+ d :* c) :- (a :+ d) :* c := con (ℤ.+ 0)) refl a b c d

ch3 : ∀ a b c d → (c * b + d * d) - (a + d) * d + (a * d - b * c) ≈ 0#
ch3 a b c d = solve 4 (λ a b c d → (c :* b :+ d :* d) :- (a :+ d) :* d :+ (a :* d :- b :* c) := con (ℤ.+ 0)) refl a b c d

e-r2 : ∀ a b c d e f g h i j k l → (a + d) * (e + h) * (i + l) - (a + d) * ((e * i + f * k) + (g * j + h * l)) - (e + h) * ((i * a + j * c) + (k * b + l * d)) - (i + l) * ((a * e + b * g) + (c * f + d * h)) + ((a * (e * i + f * k) + b * (g * i + h * k)) + (c * (e * j + f * l) + d * (g * j + h * l))) + ((a * (i * e + j * g) + b * (k * e + l * g)) + (c * (i * f + j * h) + d * (k * f + l * h))) ≈ 0#
e-r2 a b c d e f g h i j k l = solve 12 (λ a b c d e f g h i j k l → (a :+ d) :* (e :+ h) :* (i :+ l) :- (a :+ d) :* ((e :* i :+ f :* k) :+ (g :* j :+ h :* l)) :- (e :+ h) :* ((i :* a :+ j :* c) :+ (k :* b :+ l :* d)) :- (i :+ l) :* ((a :* e :+ b :* g) :+ (c :* f :+ d :* h)) :+ ((a :* (e :* i :+ f :* k) :+ b :* (g :* i :+ h :* k)) :+ (c :* (e :* j :+ f :* l) :+ d :* (g :* j :+ h :* l))) :+ ((a :* (i :* e :+ j :* g) :+ b :* (k :* e :+ l :* g)) :+ (c :* (i :* f :+ j :* h) :+ d :* (k :* f :+ l :* h))) := con (ℤ.+ 0)) refl a b c d e f g h i j k l
