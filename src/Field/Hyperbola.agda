{-# OPTIONS --safe --without-K #-}
-- Points on the hyperbola xy = r over a finite field.
--
-- Let _·_ be an associative multiplication on Fin q with unit 1, absorbing
-- 0 (0·y = 0) and two-sided inverses of nonzero elements (a finite group with
-- zero, e.g. the multiplicative monoid of a finite field). Then
--   #{(x, y) : x·y = r} + 1 = q + q·[r = 0]              (`hyperbola`),
-- i.e. q − 1 solutions for r ≠ 0 and 2q − 1 for r = 0.
-- Proof: for x ≠ 0 exactly one y, namely x⁻¹·r, satisfies x·y = r
-- (`unique-solution`); for x = 0 the equation reads 0 = r.
-- Source: TauCeti `FieldTheory/Finite/Hyperbola.lean`,
-- `ncard_setOf_fst_mul_snd_eq` (constructive counterpart: counting by
-- finite sums, under group-with-zero laws only).
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; sym; trans)
open import Data.Product.Base using (∃; _×_; _,_)
module Field.Hyperbola {n : ℕ}
  (_·_ : Fin (suc n) → Fin (suc n) → Fin (suc n)) (one : Fin (suc n))
  (assoc : ∀ a b c → (a · b) · c ≡ a · (b · c))
  (identityˡ : ∀ y → one · y ≡ y)
  (zeroˡ : ∀ y → zero · y ≡ zero)
  (inverse : ∀ x → x ≢ zero → ∃ λ u → u · x ≡ one × x · u ≡ one) where

open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (yes; no; does)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

q : ℕ
q = suc n

[_] : Bool → ℕ
[ true ] = 1
[ false ] = 0

Σ : ∀ {m} → (Fin m → ℕ) → ℕ
Σ {zero} f = 0
Σ {suc m} f = f zero + Σ (λ i → f (suc i))

private
  Σ-cong : ∀ {m} {f g : Fin m → ℕ} → (∀ i → f i ≡ g i) → Σ f ≡ Σ g
  Σ-cong {zero} e = refl
  Σ-cong {suc m} e = P.cong₂ _+_ (e zero) (Σ-cong (λ i → e (suc i)))

  Σ-const : ∀ m c → Σ {m} (λ _ → c) ≡ m * c
  Σ-const zero c = refl
  Σ-const (suc m) c = cong (c +_) (Σ-const m c)

  -- Σ_y [y = c] = 1.
  Σ-single : ∀ {m} (c : Fin m) → Σ (λ y → [ does (y ≟ c) ]) ≡ 1
  Σ-single {suc m} zero = cong suc (trans (Σ-cong {m} {f = λ i → [ does (suc i ≟ zero) ]} {g = λ _ → 0} (λ i → refl)) (trans (Σ-const m 0) (ℕP.*-zeroʳ m)))
    where import Data.Nat.Properties as ℕP
  Σ-single {suc m} (suc c) = Σ-single c


-- For x ≠ 0: x·y = r ⇔ y = x⁻¹·r.
unique-solution : ∀ x r → x ≢ zero → Σ (λ y → [ does ((x · y) ≟ r) ]) ≡ 1
unique-solution x r nz with inverse x nz
... | u , ux , xu = trans (Σ-cong same) (Σ-single (u · r))
  where
  same : ∀ y → [ does ((x · y) ≟ r) ] ≡ [ does (y ≟ (u · r)) ]
  same y with (x · y) ≟ r | y ≟ (u · r)
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes e | no ne = Data.Empty.⊥-elim (ne (trans (sym (identityˡ y)) (trans (cong (_· y) (sym ux)) (trans (assoc u x y) (cong (u ·_) e)))))
    where import Data.Empty
  ... | no ne | yes e = Data.Empty.⊥-elim (ne (trans (cong (x ·_) e) (trans (sym (assoc x u r)) (trans (cong (_· r) xu) (identityˡ r)))))
    where import Data.Empty

-- #{(x, y) : x·y = r} + 1 = q + q·[r = 0].
hyperbola : ∀ r → Σ (λ x → Σ (λ y → [ does ((x · y) ≟ r) ])) + 1 ≡ q + q * [ does (zero ≟ r) ]
hyperbola r = begin
  (Σ (λ y → [ does ((zero · y) ≟ r) ]) + Σ (λ x → Σ (λ y → [ does ((suc x · y) ≟ r) ]))) + 1
    ≡⟨ cong (_+ 1) (P.cong₂ _+_ (trans (Σ-cong at-zero) (Σ-const q _)) (trans (Σ-cong (λ x → unique-solution (suc x) r (λ ()))) (Σ-const n 1))) ⟩
  (q * [ does (zero ≟ r) ] + n * 1) + 1 ≡⟨ arith q n [ does (zero ≟ r) ] ⟩
  q + q * [ does (zero ≟ r) ] ∎
  where
  open P.≡-Reasoning
  at-zero : ∀ y → [ does ((zero · y) ≟ r) ] ≡ [ does (zero ≟ r) ]
  at-zero y = cong (λ z → [ does (z ≟ r) ]) (zeroˡ y)
  arith : ∀ q′ n′ b → (q′ * b + n′ * 1) + 1 ≡ suc n′ + q′ * b
  arith = solve-∀
