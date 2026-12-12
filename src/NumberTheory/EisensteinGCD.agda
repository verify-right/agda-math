------------------------------------------------------------------------
-- Greatest common divisors in the Eisenstein integers
--
-- The norm N(a + bω) = a² − ab + b² is nonnegative and vanishes only at
-- 0, because 4N = (2a − b)² + 3b² (`four-norm`).  With the division of
-- NumberTheory.EisensteinDivision (4N(r) ≤ 3N(b), so N(r) < N(b)),
-- Algebra.EuclideanGCD gives extended gcds in ℤ[ω].
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 1, §4 (ℤ[ω] is a principal ideal
-- domain).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinGCD where

open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; _-_; _+_; _*_; _≤_; ∣_∣)
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Base as ℕ
open ℕ using (ℕ; suc; zero)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import NumberTheory.EisensteinDivision using (module E; module Division)
open E using (Q; _+ω_; re; im; norm; _⊗_; _⊕_; orderRing)

private
  square : ∀ x → x * x ≡ + (∣ x ∣ ℕ.* ∣ x ∣)
  square (+ m)    = sym (ℤP.pos-* m m)
  square -[1+ m ] = refl

-- 4 N(a + bω) = (2a − b)² + 3 b².
four-norm : ∀ a b → + 4 * norm (a +ω b) ≡ (a + a - b) * (a + a - b) + + 3 * (b * b)
four-norm a b = law a b
  where
  law : ∀ a b → + 4 * (a * a + (- + 1) * (a * b) + + 1 * (b * b))
                ≡ (a + a - b) * (a + a - b) + + 3 * (b * b)
  law = solve-∀

private
  s : ℤ → ℤ → ℕ
  s a b = ∣ a + a - b ∣ ℕ.* ∣ a + a - b ∣ ℕ.+ 3 ℕ.* (∣ b ∣ ℕ.* ∣ b ∣)

  four-norm-ℕ : ∀ a b → + 4 * norm (a +ω b) ≡ + s a b
  four-norm-ℕ a b = trans (four-norm a b)
    (trans (cong₂ _+_ (square (a + a - b)) (cong (+ 3 *_) (square b)))
      (trans (cong (λ t → + (∣ a + a - b ∣ ℕ.* ∣ a + a - b ∣) + t) (sym (ℤP.pos-* 3 (∣ b ∣ ℕ.* ∣ b ∣))))
             (sym (ℤP.pos-+ (∣ a + a - b ∣ ℕ.* ∣ a + a - b ∣) (3 ℕ.* (∣ b ∣ ℕ.* ∣ b ∣))))))

  nonneg : ∀ x → + 0 ≤ norm x
  nonneg (a +ω b) = ℤP.*-cancelˡ-≤-pos (+ 0) (norm (a +ω b)) (+ 4)
    (subst (+ 0 ≤_) (sym (four-norm-ℕ a b)) (ℤ.+≤+ ℕ.z≤n))

size : Q → ℕ
size x = ∣ norm x ∣

norm-size : ∀ x → norm x ≡ + size x
norm-size x = sym (ℤP.0≤i⇒+∣i∣≡i (nonneg x))

size-zero : ∀ x → size x ≡ 0 → x E.≋ E.zeroQ
size-zero (a +ω b) s≡0 = a≡0 , b≡0
  where
  N0 : norm (a +ω b) ≡ + 0
  N0 = trans (norm-size (a +ω b)) (cong +_ s≡0)
  total : s a b ≡ 0
  total = ℤP.+-injective (trans (sym (four-norm-ℕ a b)) (cong (+ 4 *_) N0))
  zero-sq : ∀ x → ∣ x ∣ ℕ.* ∣ x ∣ ≡ 0 → x ≡ + 0
  zero-sq x eq with ∣ x ∣ in e
  ... | zero = ℤP.∣i∣≡0⇒i≡0 e
  ... | suc m = ⊥-elim (absurd eq)
    where
    absurd : suc m ℕ.* suc m ≢ 0
    absurd ()
  X = ∣ a + a - b ∣ ℕ.* ∣ a + a - b ∣
  Y = ∣ b ∣ ℕ.* ∣ b ∣
  X≡0 : X ≡ 0
  X≡0 = ℕP.m+n≡0⇒m≡0 X total
  Y≡0 : Y ≡ 0
  Y≡0 = ℕP.*-cancelˡ-≡ Y 0 3 (trans (ℕP.m+n≡0⇒n≡0 X total) (sym (ℕP.*-zeroʳ 3)))
  b≡0 : b ≡ + 0
  b≡0 = zero-sq b Y≡0
  a≡0 : a ≡ + 0
  a≡0 = ℤP.*-cancelˡ-≡ (+ 2) a (+ 0)
          (trans (sym (twice a)) (trans (cong (λ t → a + a - t) (sym b≡0)) (zero-sq (a + a - b) X≡0)))
    where
    twice : ∀ a → a + a - + 0 ≡ + 2 * a
    twice = solve-∀

private
  quarter : ∀ r k → 4 ℕ.* r ℕ.≤ 3 ℕ.* suc k → r ℕ.< suc k
  quarter r k le = ℕP.*-cancelˡ-< 4 r (suc k)
    (ℕP.≤-<-trans le (ℕP.*-monoˡ-< (suc k) (ℕP.n<1+n 3)))

Divides : Q → Q → Set
Divides a b = Σ Q λ q → Σ Q λ r → (a E.≋ ((q ⊗ b) ⊕ r)) × (size r ℕ.< size b)

divide : ∀ a b → size b ≢ 0 → Divides a b
divide a b nz = divide′ (size b) refl nz
  where
  divide′ : ∀ m → size b ≡ m → m ≢ 0 → Divides a b
  divide′ zero    _  nz = ⊥-elim (nz refl)
  divide′ (suc k) eq _  =
    quotient , remainder , (division-re , division-im) ,
    subst (size remainder ℕ.<_) (sym eq) (quarter (size remainder) k bound)
    where
    nb : norm b ≡ + suc k
    nb = trans (norm-size b) (cong +_ eq)
    open Division a b k nb
    bound : 4 ℕ.* size remainder ℕ.≤ 3 ℕ.* suc k
    bound = ℤP.drop‿+≤+ (subst₂ _≤_
      (trans (cong (+ 4 *_) (norm-size remainder)) (sym (ℤP.pos-* 4 (size remainder))))
      (trans (cong (+ 3 *_) nb) (sym (ℤP.pos-* 3 (suc k))))
      remainder-small)

open import Algebra.EuclideanGCD orderRing size size-zero divide public
