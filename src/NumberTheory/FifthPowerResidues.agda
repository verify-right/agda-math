{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Fifth powers modulo 25, and one of x, y, z is divisible by 5
--
-- `fifth-power-residue`: (r + 5q)⁵ = r⁵ + 25·E(r,q) with an explicit E.
-- So x⁵ mod 25 depends only on x mod 5; for 5 ∤ x it is 1, 7, 18 or 24.
-- `five-divides-one`: if x⁵ + y⁵ = z⁵ in ℤ, then 5 divides x, y or z.
-- Proof: write x = r + 5q with 0 ≤ r < 5 and likewise for y and z.  Then
-- r⁵ + s⁵ − t⁵ is a multiple of 25.  `residue-check` decides, on the 125
-- closed residue triples, that this fails when r, s, t are all nonzero.
--
-- Counterpart of the lemmas `residue` and `one_multiple` of the formal
-- proof of Fermat's Last Theorem for n = 5 in the project "FLT Short"
-- (file GoldenFive.lean).  This module has not been compiled against that
-- file; the argument is the elementary congruence check x⁵ mod 25.
------------------------------------------------------------------------
module NumberTheory.FifthPowerResidues where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Divisibility.Signed as S using (_∣?_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (from-yes; _⊎?_; ¬?)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open import Data.Integer.Tactic.RingSolver using (solve-∀)

-- The cofactor E(r,q) = r⁴q + 10r³q² + 50r²q³ + 125rq⁴ + 125q⁵.
E : ℤ → ℤ → ℤ
E r q = r ℤ.* (r ℤ.* (r ℤ.* (r ℤ.* q)))
  ℤ.+ + 10 ℤ.* (r ℤ.* (r ℤ.* (r ℤ.* (q ℤ.* q))))
  ℤ.+ + 50 ℤ.* (r ℤ.* (r ℤ.* (q ℤ.* (q ℤ.* q))))
  ℤ.+ + 125 ℤ.* (r ℤ.* (q ℤ.* (q ℤ.* (q ℤ.* q))))
  ℤ.+ + 125 ℤ.* (q ℤ.* (q ℤ.* (q ℤ.* (q ℤ.* q))))

-- (r + 5q)⁵ = r⁵ + 25·E(r,q).
fifth-power-residue : ∀ r q →
  CP.pow (r ℤ.+ q ℤ.* + 5) 5 ≡ CP.pow r 5 ℤ.+ E r q ℤ.* + 25
fifth-power-residue = solve-∀'
  where
  solve-∀' : ∀ r q →
    (r ℤ.+ q ℤ.* + 5) ℤ.* ((r ℤ.+ q ℤ.* + 5) ℤ.* ((r ℤ.+ q ℤ.* + 5) ℤ.* ((r ℤ.+ q ℤ.* + 5) ℤ.* ((r ℤ.+ q ℤ.* + 5) ℤ.* + 1))))
    ≡ r ℤ.* (r ℤ.* (r ℤ.* (r ℤ.* (r ℤ.* + 1)))) ℤ.+ (r ℤ.* (r ℤ.* (r ℤ.* (r ℤ.* q)))
      ℤ.+ + 10 ℤ.* (r ℤ.* (r ℤ.* (r ℤ.* (q ℤ.* q))))
      ℤ.+ + 50 ℤ.* (r ℤ.* (r ℤ.* (q ℤ.* (q ℤ.* q))))
      ℤ.+ + 125 ℤ.* (r ℤ.* (q ℤ.* (q ℤ.* (q ℤ.* q))))
      ℤ.+ + 125 ℤ.* (q ℤ.* (q ℤ.* (q ℤ.* (q ℤ.* q))))) ℤ.* + 25
  solve-∀' = solve-∀

private
  -- r⁵ + s⁵ − t⁵ is not a multiple of 25 unless some residue is 0.
  Bad : Fin 5 → Fin 5 → Fin 5 → Set
  Bad r s t = (toℕ r ≡ 0) ⊎ (toℕ s ≡ 0) ⊎ (toℕ t ≡ 0) ⊎
    ¬ (+ 25 S.∣ (CP.pow (+ toℕ r) 5 ℤ.+ CP.pow (+ toℕ s) 5) ℤ.- CP.pow (+ toℕ t) 5)

  bad? : ∀ r s t → Dec (Bad r s t)
  bad? r s t = (toℕ r NP.≟ 0) ⊎? ((toℕ s NP.≟ 0) ⊎? ((toℕ t NP.≟ 0) ⊎?
    (¬? ((+ 25) ∣? ((CP.pow (+ toℕ r) 5 ℤ.+ CP.pow (+ toℕ s) 5) ℤ.- CP.pow (+ toℕ t) 5)))))

residue-check : ∀ r s t → Bad r s t
residue-check = from-yes (FP.all? λ r → FP.all? λ s → FP.all? λ t → bad? r s t)

private
  res : ℤ → Fin 5
  res x = fromℕ< (n%ℕd<d x 5)

  decomp : ∀ x → x ≡ + toℕ (res x) ℤ.+ (x ℤ./ℕ 5) ℤ.* + 5
  decomp x = trans (a≡a%ℕn+[a/ℕn]*n x 5) (cong (λ r → + r ℤ.+ (x ℤ./ℕ 5) ℤ.* + 5) (sym (FP.toℕ-fromℕ< (n%ℕd<d x 5))))

  -- x⁵ = r⁵ + 25·E for the residue r of x.
  pow5 : ∀ x → Σ ℤ λ e → CP.pow x 5 ≡ CP.pow (+ toℕ (res x)) 5 ℤ.+ e ℤ.* + 25
  pow5 x = E (+ toℕ (res x)) (x ℤ./ℕ 5) , trans (cong (λ w → CP.pow w 5) (decomp x)) (fifth-power-residue (+ toℕ (res x)) (x ℤ./ℕ 5))

  zero-div : ∀ x → toℕ (res x) ≡ 0 → Σ ℤ λ q → x ≡ q ℤ.* + 5
  zero-div x h = (x ℤ./ℕ 5) , (trans (decomp x) (trans (cong (λ r → + r ℤ.+ (x ℤ./ℕ 5) ℤ.* + 5) h) (ZP.+-identityˡ _)))

  div25 : ∀ k D → k ≡ D ℤ.* + 25 → + 25 S.∣ k
  div25 k D e = S.divides D e

  combine : ∀ a b c A B C →
    (a ℤ.+ A ℤ.* + 25) ℤ.+ (b ℤ.+ B ℤ.* + 25) ≡ c ℤ.+ C ℤ.* + 25 →
    (a ℤ.+ b) ℤ.- c ≡ (C ℤ.- A ℤ.- B) ℤ.* + 25
  combine a b c A B C e =
    trans (L a b c A B C)
      (trans (cong (λ w → w ℤ.- (c ℤ.+ C ℤ.* + 25) ℤ.+ (C ℤ.- A ℤ.- B) ℤ.* + 25) e)
        (trans (cong (ℤ._+ (C ℤ.- A ℤ.- B) ℤ.* + 25) (ZP.+-inverseʳ (c ℤ.+ C ℤ.* + 25)))
          (ZP.+-identityˡ _)))
    where
    L : ∀ a b c A B C → (a ℤ.+ b) ℤ.- c ≡
      ((a ℤ.+ A ℤ.* + 25) ℤ.+ (b ℤ.+ B ℤ.* + 25)) ℤ.- (c ℤ.+ C ℤ.* + 25) ℤ.+ (C ℤ.- A ℤ.- B) ℤ.* + 25
    L = solve-∀

-- If x⁵ + y⁵ = z⁵ in ℤ, then 5 divides x, y or z.
five-divides-one : ∀ {x y z} → CP.pow x 5 ℤ.+ CP.pow y 5 ≡ CP.pow z 5 →
  (Σ ℤ λ q → x ≡ q ℤ.* + 5) ⊎ (Σ ℤ λ q → y ≡ q ℤ.* + 5) ⊎ (Σ ℤ λ q → z ≡ q ℤ.* + 5)
five-divides-one {x} {y} {z} e = go (residue-check (res x) (res y) (res z))
  where
  go : Bad (res x) (res y) (res z) → (Σ ℤ λ q → x ≡ q ℤ.* + 5) ⊎ (Σ ℤ λ q → y ≡ q ℤ.* + 5) ⊎ (Σ ℤ λ q → z ≡ q ℤ.* + 5)
  go (inj₁ h) = inj₁ (zero-div x h)
  go (inj₂ (inj₁ h)) = inj₂ (inj₁ (zero-div y h))
  go (inj₂ (inj₂ (inj₁ h))) = inj₂ (inj₂ (zero-div z h))
  go (inj₂ (inj₂ (inj₂ n25))) = ⊥-elim (n25 (div25 _ (Ez ℤ.- Ex ℤ.- Ey) (combine a b c Ex Ey Ez sum)))
    where
    a = CP.pow (+ toℕ (res x)) 5
    b = CP.pow (+ toℕ (res y)) 5
    c = CP.pow (+ toℕ (res z)) 5
    Ex = proj₁ (pow5 x)
    Ey = proj₁ (pow5 y)
    Ez = proj₁ (pow5 z)
    sum : (a ℤ.+ Ex ℤ.* + 25) ℤ.+ (b ℤ.+ Ey ℤ.* + 25) ≡ c ℤ.+ Ez ℤ.* + 25
    sum = trans (cong₂ ℤ._+_ (sym (proj₂ (pow5 x))) (sym (proj₂ (pow5 y)))) (trans e (proj₂ (pow5 z)))
