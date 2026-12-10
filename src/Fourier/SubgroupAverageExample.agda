{-# OPTIONS --safe --without-K #-}
-- G = (Z/2)² as pairs of booleans under xor, H = {(0,0), (1,0)}. Over ℚ,
-- χ(a, b) = (−1)ᵇ is trivial on H, so P χ = 2χ; ψ(a, b) = (−1)ᵃ is not
-- (ψ(1,0) − 1 = −2 has inverse −1/2), so P ψ = 0. P(P f) = 2·P f for all f.
module Fourier.SubgroupAverageExample where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Bool.Properties using (xor-assoc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Permutation using (id; transpose)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Product.Base using (_×_; _,_)
import Data.Rational.Base
open import Data.Rational.Base using (ℚ; _/_; 1ℚ; 0ℚ; _+_; _*_)
import Data.Fin.Permutation
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Fourier.SubgroupAverage QP.+-*-commutativeRing

G = Bool × Bool

_∙_ : G → G → G
(a , b) ∙ (c , d) = (a xor c , b xor d)

assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
assoc (a , b) (c , d) (e , f) = cong₂ _,_ (xor-assoc a c e) (xor-assoc b d f)

h : Fin 2 → G
h zero = (false , false)
h (suc zero) = (true , false)

π : Fin 2 → Data.Fin.Permutation.Permutation 2 2
π zero = id
π (suc zero) = transpose zero (suc zero)

closed : ∀ i j → h (π i Data.Fin.Permutation.⟨$⟩ʳ j) ≡ h i ∙ h j
closed zero zero = refl
closed zero (suc zero) = refl
closed (suc zero) zero = refl
closed (suc zero) (suc zero) = refl

sign : Bool → ℚ
sign false = 1ℚ
sign true = -[1+ 0 ] / 1

χ ψ : G → ℚ
χ (_ , b) = sign b
ψ (a , _) = sign a

hom-χ : ∀ x y → χ (x ∙ y) ≡ χ x * χ y
hom-χ (_ , false) (_ , false) = refl
hom-χ (_ , false) (_ , true) = refl
hom-χ (_ , true) (_ , false) = refl
hom-χ (_ , true) (_ , true) = refl

hom-ψ : ∀ x y → ψ (x ∙ y) ≡ ψ x * ψ y
hom-ψ (false , _) (false , _) = refl
hom-ψ (false , _) (true , _) = refl
hom-ψ (true , _) (false , _) = refl
hom-ψ (true , _) (true , _) = refl

-- 2 × χ x unfolds to χ x + (χ x + 0).
trivial : ∀ x → Av _∙_ assoc h π closed χ x ≡ χ x + (χ x + 0ℚ)
trivial x = character-trivial _∙_ assoc h π closed χ hom-χ (λ { zero → refl ; (suc zero) → refl }) x

killed : ∀ x → Av _∙_ assoc h π closed ψ x ≡ 0ℚ
killed = character-nontrivial _∙_ assoc h π closed ψ hom-ψ (suc zero) (-[1+ 0 ] / 2) refl
