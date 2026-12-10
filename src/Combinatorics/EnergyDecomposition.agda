{-# OPTIONS --safe --without-K #-}
-- Additive energy splits by the coincidence pattern of a solution.
--
-- Let G be enumerated as Fin N with a commutative addition ⊕ that is
-- cancellative (a ⊕ b = a ⊕ d ⇒ b = d) and has no 2-torsion in the form
-- a ⊕ a = c ⊕ c ⇒ a = c (ℤ/n for odd n). For S ⊆ G of size w the ordered
-- energy E = #{(a, b, c, d) ∈ S⁴ : a ⊕ b = c ⊕ d} satisfies
--   E + w = 2w² + 2M + D                                   (`decomposition`)
-- where M = #{(m, x, y) ∈ S³ : x ⊕ y = m ⊕ m, x ≠ m} counts ordered
-- 3-term progressions by their middle m (M = 2A for A unordered 3-APs)
-- and D counts solutions with a, b, c, d pairwise distinct (D = 8Q for Q
-- quadruple sets with an equal-sum pairing). So E = 2w² − w + 2M + D:
-- the trivial solutions {a, b} = {c, d} contribute 2w² − w, and
-- Y = E − (2w² − w) = 2M + D is a nonnegative combination.
-- Proof: split [a ⊕ b = c ⊕ d] pointwise by a = c; a = d; a = b; c = d
-- (`split`), and sum out the forced variable in each class with the
-- point-mass identity Σ_b [a = b] f(b) = f(a).
-- Source: HQC seed-free moments report, §2 (E = 2w² − w + 4A + 8Q in
--   ℤ/p, p > 3 prime); elementary.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Combinatorics.EnergyDecomposition {N : ℕ} (_⊕_ : Fin N → Fin N → Fin N)
  (comm : ∀ a b → a ⊕ b ≡ b ⊕ a)
  (cancel : ∀ a b d → a ⊕ b ≡ a ⊕ d → b ≡ d)
  (halve : ∀ a c → a ⊕ a ≡ c ⊕ c → a ≡ c)
  (s : Fin N → Bool) where

open import Data.Nat.Base using (zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (true; false; not)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality
open import Data.Empty using (⊥-elim)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+; sum-replicate-zero)
import Algebra.Bundles
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeSemiring.semiring NP.+-*-commutativeSemiring) using (*-distribˡ-sum)

ι : Bool → ℕ
ι true = 1
ι false = 0

σ : Fin N → ℕ
σ x = ι (s x)

_≐_ : Fin N → Fin N → Bool
x ≐ y = does (x ≟ y)

Σ : (Fin N → ℕ) → ℕ
Σ = sum {N}

energy w centred distinct : ℕ
energy = Σ λ a → Σ λ b → Σ λ c → Σ λ d → σ a * σ b * σ c * σ d * ι ((a ⊕ b) ≐ (c ⊕ d))
w = Σ σ
centred = Σ λ m → Σ λ x → Σ λ y → σ m * σ x * σ y * (ι (not (x ≐ m)) * ι ((x ⊕ y) ≐ (m ⊕ m)))
distinct = Σ λ a → Σ λ b → Σ λ c → Σ λ d → σ a * σ b * σ c * σ d *
  (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (not (a ≐ b)) * ι (not (c ≐ d)) * ι ((a ⊕ b) ≐ (c ⊕ d)))

private
  split : ∀ p q r t e → ι e ≡ ι p * ι e + ι (not p) * ι q * ι e + ι (not p) * ι (not q) * ι r * ι e
                        + ι (not p) * ι (not q) * ι (not r) * ι t * ι e + ι (not p) * ι (not q) * ι (not r) * ι (not t) * ι e
  split true true true true true = refl
  split true true true true false = refl
  split true true true false true = refl
  split true true true false false = refl
  split true true false true true = refl
  split true true false true false = refl
  split true true false false true = refl
  split true true false false false = refl
  split true false true true true = refl
  split true false true true false = refl
  split true false true false true = refl
  split true false true false false = refl
  split true false false true true = refl
  split true false false true false = refl
  split true false false false true = refl
  split true false false false false = refl
  split false true true true true = refl
  split false true true true false = refl
  split false true true false true = refl
  split false true true false false = refl
  split false true false true true = refl
  split false true false true false = refl
  split false true false false true = refl
  split false true false false false = refl
  split false false true true true = refl
  split false false true true false = refl
  split false false true false true = refl
  split false false true false false = refl
  split false false false true true = refl
  split false false false true false = refl
  split false false false false true = refl
  split false false false false false = refl
  Σ-cong : ∀ {f g : Fin N → ℕ} → (∀ x → f x ≡ g x) → Σ f ≡ Σ g
  Σ-cong e = sum-cong-≋ {N} e

  Σ-scale : ∀ c (f : Fin N → ℕ) → Σ (λ x → c * f x) ≡ c * Σ f
  Σ-scale c f = sym (*-distribˡ-sum {N} c f)

  Σ-+ : ∀ (f g : Fin N → ℕ) → Σ (λ x → f x + g x) ≡ Σ f + Σ g
  Σ-+ f g = ∑-distrib-+ {N} f g

  idem : ∀ x → σ x * σ x ≡ σ x
  idem x with s x
  ... | true = refl
  ... | false = refl

  -- Σ_b [a = b]·f(b) = f(a).
  point-at : ∀ {n} (a : Fin n) (f : Fin n → ℕ) → sum {n} (λ b → ι (does (a ≟ b)) * f b) ≡ f a
  point-at {suc n} F.zero f = trans (cong (λ t → 1 * f F.zero + t) (sum-cong-≋ {n} (λ b → refl))) (trans (cong (1 * f F.zero +_) (sum-replicate-zero n)) (trans (NP.+-identityʳ _) (NP.*-identityˡ _)))
  point-at {suc n} (F.suc a) f = trans (sum-cong-≋ {n} (λ b → cong (λ t → ι t * f (F.suc b)) (suc-eq a b))) (point-at a (λ b → f (F.suc b)))
    where
    suc-eq : ∀ {n} (a b : Fin n) → does (F.suc a ≟ F.suc b) ≡ does (a ≟ b)
    suc-eq a b with a ≟ b
    ... | yes _ = refl
    ... | no _ = refl

  point : ∀ a (f : Fin N → ℕ) → Σ (λ b → ι (a ≐ b) * f b) ≡ f a
  point = point-at

  flip-≐ : ∀ x y → (x ≐ y) ≡ (y ≐ x)
  flip-≐ x y with x ≟ y | y ≟ x
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes e | no ne = ⊥-elim (ne (sym e))
  ... | no ne | yes e = ⊥-elim (ne (sym e))

  -- [a ⊕ b = a ⊕ d] = [b = d].
  cancel-test : ∀ a b d → ((a ⊕ b) ≐ (a ⊕ d)) ≡ (b ≐ d)
  cancel-test a b d with (a ⊕ b) ≟ (a ⊕ d) | b ≟ d
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes e | no ne = ⊥-elim (ne (cancel a b d e))
  ... | no ne | yes refl = ⊥-elim (ne refl)

  -- Class 3: [a ≠ c][a ≠ d][a ⊕ a = c ⊕ d] = [c ≠ a][c ⊕ d = a ⊕ a].
  cls3 : ∀ a c d → ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι ((a ⊕ a) ≐ (c ⊕ d)) ≡ ι (not (c ≐ a)) * ι ((c ⊕ d) ≐ (a ⊕ a))
  cls3 a c d rewrite flip-≐ c a | flip-≐ (c ⊕ d) (a ⊕ a) with a ≟ c
  ... | yes _ = refl
  ... | no a≢c with a ≟ d | (a ⊕ a) ≟ (c ⊕ d)
  ...   | yes _ | no _ = refl
  ...   | no _ | no _ = refl
  ...   | no _ | yes _ = refl
  ...   | yes refl | yes e = ⊥-elim (a≢c (cancel a a c (trans e (comm c a))))

  -- Class 4: [a ≠ c]²[a ≠ b][a ⊕ b = c ⊕ c] = [a ≠ c][a ⊕ b = c ⊕ c].
  cls4 : ∀ a b c → ι (not (a ≐ c)) * ι (not (a ≐ c)) * ι (not (a ≐ b)) * ι ((a ⊕ b) ≐ (c ⊕ c)) ≡ ι (not (a ≐ c)) * ι ((a ⊕ b) ≐ (c ⊕ c))
  cls4 a b c with a ≟ c
  ... | yes _ = refl
  ... | no a≢c with a ≟ b | (a ⊕ b) ≟ (c ⊕ c)
  ...   | yes _ | no _ = refl
  ...   | no _ | no _ = refl
  ...   | no _ | yes _ = refl
  ...   | yes refl | yes e = ⊥-elim (a≢c (halve a c e))

  Σ4 : (Fin N → Fin N → Fin N → Fin N → ℕ) → ℕ
  Σ4 F = Σ λ a → Σ λ b → Σ λ c → Σ λ d → F a b c d

  Σ4-+ : ∀ F G → Σ4 (λ a b c d → F a b c d + G a b c d) ≡ Σ4 F + Σ4 G
  Σ4-+ F G = trans (Σ-cong λ a → trans (Σ-cong λ b → trans (Σ-cong λ c → Σ-+ _ _) (Σ-+ _ _)) (Σ-+ _ _)) (Σ-+ _ _)

  T : Fin N → Fin N → Fin N → Fin N → ℕ
  T a b c d = σ a * σ b * σ c * σ d

  e : Fin N → Fin N → Fin N → Fin N → Bool
  e a b c d = (a ⊕ b) ≐ (c ⊕ d)

  K1 K2 K3 K4 : ℕ
  K1 = Σ4 λ a b c d → T a b c d * (ι (a ≐ c) * ι (e a b c d))
  K2 = Σ4 λ a b c d → T a b c d * (ι (not (a ≐ c)) * ι (a ≐ d) * ι (e a b c d))
  K3 = Σ4 λ a b c d → T a b c d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (a ≐ b) * ι (e a b c d))
  K4 = Σ4 λ a b c d → T a b c d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (not (a ≐ b)) * ι (c ≐ d) * ι (e a b c d))

  splitting : energy ≡ K1 + K2 + K3 + K4 + distinct
  splitting = trans (Σ-cong λ a → Σ-cong λ b → Σ-cong λ c → Σ-cong λ d →
      trans (cong (T a b c d *_) (split (a ≐ c) (a ≐ d) (a ≐ b) (c ≐ d) (e a b c d)))
        (dist (T a b c d) _ _ _ _ _))
    (trans (Σ4-+ _ _) (cong (_+ distinct) (trans (Σ4-+ _ _) (cong (_+ K4) (trans (Σ4-+ _ _) (cong (_+ K3) (Σ4-+ _ _)))))))
    where
    dist : ∀ t x y z u v → t * (x + y + z + u + v) ≡ t * x + t * y + t * z + t * u + t * v
    dist = solve-∀

  -- Σ_x f(x)·σ(x) weighted by a point mass.
  point-σ : ∀ a (f : Fin N → ℕ) → Σ (λ b → σ b * (ι (a ≐ b) * f b)) ≡ σ a * f a
  point-σ a f = trans (Σ-cong λ b → arr (σ b) (ι (a ≐ b)) (f b)) (point a (λ b → σ b * f b))
    where arr : ∀ x y z → x * (y * z) ≡ y * (x * z)
          arr = solve-∀

  K1-value : K1 ≡ w * w
  K1-value = trans (Σ-cong λ a → Σ-cong λ b → row a b) (trans (Σ-cong λ a → Σ-scale (σ a) σ) (trans (Σ-scale′ w) refl))
    where
    Σ-scale′ : ∀ c → Σ (λ a → σ a * c) ≡ Σ σ * c
    Σ-scale′ c = trans (Σ-cong λ a → NP.*-comm (σ a) c) (trans (Σ-scale c σ) (NP.*-comm c (Σ σ)))
    row : ∀ a b → Σ (λ c → Σ λ d → T a b c d * (ι (a ≐ c) * ι (e a b c d))) ≡ σ a * σ b
    row a b = begin
      Σ (λ c → Σ λ d → T a b c d * (ι (a ≐ c) * ι (e a b c d)))
        ≡⟨ Σ-cong (λ c → trans (Σ-cong λ d → arr (σ a) (σ b) (σ c) (σ d) (ι (a ≐ c)) (ι (e a b c d)))
             (Σ-scale (ι (a ≐ c) * (σ a * σ b * σ c)) _)) ⟩
      Σ (λ c → ι (a ≐ c) * (σ a * σ b * σ c) * Σ (λ d → σ d * ι (e a b c d)))
        ≡⟨ Σ-cong (λ c → NP.*-assoc (ι (a ≐ c)) _ _) ⟩
      Σ (λ c → ι (a ≐ c) * ((σ a * σ b * σ c) * Σ (λ d → σ d * ι (e a b c d))))
        ≡⟨ point a (λ c → (σ a * σ b * σ c) * Σ (λ d → σ d * ι (e a b c d))) ⟩
      (σ a * σ b * σ a) * Σ (λ d → σ d * ι (e a b a d))
        ≡⟨ cong ((σ a * σ b * σ a) *_) (trans (Σ-cong λ d → trans (cong (λ t → σ d * ι t) (cancel-test a b d)) (NP.*-comm (σ d) _)) (point b σ)) ⟩
      (σ a * σ b * σ a) * σ b
        ≡⟨ arr′ (σ a) (σ b) ⟩
      (σ a * σ a) * (σ b * σ b)
        ≡⟨ cong₂ _*_ (idem a) (idem b) ⟩
      σ a * σ b ∎
      where
      open ≡-Reasoning
      arr : ∀ a b c d x y → a * b * c * d * (x * y) ≡ x * (a * b * c) * (d * y)
      arr = solve-∀
      arr′ : ∀ a b → a * b * a * b ≡ (a * a) * (b * b)
      arr′ = solve-∀

  Σ2-scale : ∀ k (f : Fin N → Fin N → ℕ) → Σ (λ c → Σ λ d → k * f c d) ≡ k * Σ (λ c → Σ λ d → f c d)
  Σ2-scale k f = trans (Σ-cong λ c → Σ-scale k (f c)) (Σ-scale k _)

  -- [x]·σ + [¬x]·σ = σ.
  both : ∀ x y → y * ι (not x) + ι x * y ≡ y
  both true y = trans (cong (_+ 1 * y) (NP.*-zeroʳ y)) (NP.*-identityˡ y)
  both false y = trans (NP.+-identityʳ (y * 1)) (NP.*-identityʳ y)

  K2-value : K2 + w ≡ w * w
  K2-value = trans (cong (_+ w) (Σ-cong λ a → Σ-cong λ b → row a b))
    (trans (sym (Σ-+ _ σ)) (trans (Σ-cong per-a) (trans (Σ-cong λ a → NP.*-comm (σ a) w) (Σ-scale w σ))))
    where
    open ≡-Reasoning
    row : ∀ a b → Σ (λ c → Σ λ d → T a b c d * (ι (not (a ≐ c)) * ι (a ≐ d) * ι (e a b c d))) ≡ σ a * (σ b * ι (not (a ≐ b)))
    row a b = begin
      Σ (λ c → Σ λ d → T a b c d * (ι (not (a ≐ c)) * ι (a ≐ d) * ι (e a b c d)))
        ≡⟨ Σ-cong (λ c → trans (Σ-cong λ d → arr (σ a) (σ b) (σ c) (σ d) (ι (not (a ≐ c))) (ι (a ≐ d)) (ι (e a b c d)))
             (point a (λ d → σ a * σ b * σ c * ι (not (a ≐ c)) * (σ d * ι (e a b c d))))) ⟩
      Σ (λ c → σ a * σ b * σ c * ι (not (a ≐ c)) * (σ a * ι (e a b c a)))
        ≡⟨ Σ-cong (λ c → cong (λ t → σ a * σ b * σ c * ι (not (a ≐ c)) * (σ a * ι t))
             (trans (cong (λ u → (a ⊕ b) ≐ u) (comm c a)) (cancel-test a b c))) ⟩
      Σ (λ c → σ a * σ b * σ c * ι (not (a ≐ c)) * (σ a * ι (b ≐ c)))
        ≡⟨ Σ-cong (λ c → arr₂ (σ a) (σ b) (σ c) (ι (not (a ≐ c))) (ι (b ≐ c))) ⟩
      Σ (λ c → ι (b ≐ c) * ((σ a * σ a) * σ b * σ c * ι (not (a ≐ c))))
        ≡⟨ point b (λ c → (σ a * σ a) * σ b * σ c * ι (not (a ≐ c))) ⟩
      (σ a * σ a) * σ b * σ b * ι (not (a ≐ b))
        ≡⟨ trans (cong (λ t → t * σ b * σ b * ι (not (a ≐ b))) (idem a))
             (trans (arr₃ (σ a) (σ b) (ι (not (a ≐ b)))) (cong (λ t → σ a * (t * ι (not (a ≐ b)))) (idem b))) ⟩
      σ a * (σ b * ι (not (a ≐ b))) ∎
      where
      arr : ∀ a b c d x y z → a * b * c * d * (x * y * z) ≡ y * (a * b * c * x * (d * z))
      arr = solve-∀
      arr₂ : ∀ a b c x y → a * b * c * x * (a * y) ≡ y * ((a * a) * b * c * x)
      arr₂ = solve-∀
      arr₃ : ∀ a b x → a * b * b * x ≡ a * ((b * b) * x)
      arr₃ = solve-∀
    per-a : ∀ a → Σ (λ b → σ a * (σ b * ι (not (a ≐ b)))) + σ a ≡ σ a * w
    per-a a = begin
      Σ (λ b → σ a * (σ b * ι (not (a ≐ b)))) + σ a
        ≡⟨ cong₂ _+_ (Σ-scale (σ a) _) (sym (trans (cong (σ a *_) (point a σ)) (idem a))) ⟩
      σ a * Σ (λ b → σ b * ι (not (a ≐ b))) + σ a * Σ (λ b → ι (a ≐ b) * σ b)
        ≡⟨ sym (NP.*-distribˡ-+ (σ a) _ _) ⟩
      σ a * (Σ (λ b → σ b * ι (not (a ≐ b))) + Σ (λ b → ι (a ≐ b) * σ b))
        ≡⟨ cong (σ a *_) (trans (sym (Σ-+ _ _)) (Σ-cong λ b → both (a ≐ b) (σ b))) ⟩
      σ a * w ∎

  K3-value : K3 ≡ centred
  K3-value = Σ-cong row
    where
    open ≡-Reasoning
    row : ∀ a → Σ (λ b → Σ λ c → Σ λ d → T a b c d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (a ≐ b) * ι (e a b c d)))
              ≡ Σ (λ x → Σ λ y → σ a * σ x * σ y * (ι (not (x ≐ a)) * ι ((x ⊕ y) ≐ (a ⊕ a))))
    row a = begin
      Σ (λ b → Σ λ c → Σ λ d → T a b c d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (a ≐ b) * ι (e a b c d)))
        ≡⟨ Σ-cong (λ b → trans (Σ-cong λ c → Σ-cong λ d → arr (σ a) (σ b) (σ c) (σ d) (ι (not (a ≐ c))) (ι (not (a ≐ d))) (ι (a ≐ b)) (ι (e a b c d)))
             (Σ2-scale (ι (a ≐ b) * (σ a * σ b)) _)) ⟩
      Σ (λ b → ι (a ≐ b) * (σ a * σ b) * Σ (λ c → Σ λ d → σ c * σ d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (e a b c d))))
        ≡⟨ Σ-cong (λ b → NP.*-assoc (ι (a ≐ b)) _ _) ⟩
      Σ (λ b → ι (a ≐ b) * ((σ a * σ b) * Σ (λ c → Σ λ d → σ c * σ d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (e a b c d)))))
        ≡⟨ point a (λ b → (σ a * σ b) * Σ (λ c → Σ λ d → σ c * σ d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (e a b c d)))) ⟩
      (σ a * σ a) * Σ (λ c → Σ λ d → σ c * σ d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (e a a c d)))
        ≡⟨ cong₂ _*_ (idem a) (Σ-cong λ c → Σ-cong λ d → cong (σ c * σ d *_) (cls3 a c d)) ⟩
      σ a * Σ (λ c → Σ λ d → σ c * σ d * (ι (not (c ≐ a)) * ι ((c ⊕ d) ≐ (a ⊕ a))))
        ≡⟨ sym (Σ2-scale (σ a) _) ⟩
      Σ (λ c → Σ λ d → σ a * (σ c * σ d * (ι (not (c ≐ a)) * ι ((c ⊕ d) ≐ (a ⊕ a)))))
        ≡⟨ Σ-cong (λ c → Σ-cong λ d → arr₂ (σ a) (σ c) (σ d) (ι (not (c ≐ a)) * ι ((c ⊕ d) ≐ (a ⊕ a)))) ⟩
      Σ (λ x → Σ λ y → σ a * σ x * σ y * (ι (not (x ≐ a)) * ι ((x ⊕ y) ≐ (a ⊕ a)))) ∎
      where
      arr : ∀ a b c d x y z u → a * b * c * d * (x * y * z * u) ≡ z * (a * b) * (c * d * (x * y * u))
      arr = solve-∀
      arr₂ : ∀ a c d u → a * (c * d * u) ≡ a * c * d * u
      arr₂ = solve-∀

  K4-value : K4 ≡ centred
  K4-value = trans (Σ-cong λ a → Σ-cong λ b → Σ-cong λ c → cell a b c)
    (trans (Σ-cong λ a → ∑-comm {N} {N} (λ b c → G a b c)) (∑-comm {N} {N} (λ a c → Σ λ b → G a b c)))
    where
    open ≡-Reasoning
    G : Fin N → Fin N → Fin N → ℕ
    G a b c = σ c * σ a * σ b * (ι (not (a ≐ c)) * ι ((a ⊕ b) ≐ (c ⊕ c)))
    cell : ∀ a b c → Σ (λ d → T a b c d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (not (a ≐ b)) * ι (c ≐ d) * ι (e a b c d))) ≡ G a b c
    cell a b c = begin
      Σ (λ d → T a b c d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (not (a ≐ b)) * ι (c ≐ d) * ι (e a b c d)))
        ≡⟨ Σ-cong (λ d → arr (σ a) (σ b) (σ c) (σ d) (ι (not (a ≐ c))) (ι (not (a ≐ d))) (ι (not (a ≐ b))) (ι (c ≐ d)) (ι (e a b c d))) ⟩
      Σ (λ d → ι (c ≐ d) * (σ a * σ b * σ c * σ d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (not (a ≐ b)) * ι (e a b c d))))
        ≡⟨ point c (λ d → σ a * σ b * σ c * σ d * (ι (not (a ≐ c)) * ι (not (a ≐ d)) * ι (not (a ≐ b)) * ι (e a b c d))) ⟩
      σ a * σ b * σ c * σ c * (ι (not (a ≐ c)) * ι (not (a ≐ c)) * ι (not (a ≐ b)) * ι (e a b c c))
        ≡⟨ cong₂ _*_ (trans (NP.*-assoc (σ a * σ b) (σ c) (σ c)) (cong (σ a * σ b *_) (idem c))) (cls4 a b c) ⟩
      σ a * σ b * σ c * (ι (not (a ≐ c)) * ι ((a ⊕ b) ≐ (c ⊕ c)))
        ≡⟨ cong (_* (ι (not (a ≐ c)) * ι ((a ⊕ b) ≐ (c ⊕ c)))) (arr₂ (σ a) (σ b) (σ c)) ⟩
      G a b c ∎
      where
      arr : ∀ a b c d x y z t u → a * b * c * d * (x * y * z * t * u) ≡ t * (a * b * c * d * (x * y * z * u))
      arr = solve-∀
      arr₂ : ∀ a b c → a * b * c ≡ c * a * b
      arr₂ = solve-∀

-- E + w = 2w² + 2M + D.
decomposition : energy + w ≡ 2 * (w * w) + 2 * centred + distinct
decomposition = begin
  energy + w
    ≡⟨ cong (_+ w) splitting ⟩
  K1 + K2 + K3 + K4 + distinct + w
    ≡⟨ arrange K1 K2 K3 K4 distinct w ⟩
  K1 + (K2 + w) + K3 + K4 + distinct
    ≡⟨ cong₂ (λ x y → x + y + K3 + K4 + distinct) K1-value K2-value ⟩
  w * w + w * w + K3 + K4 + distinct
    ≡⟨ cong₂ (λ x y → w * w + w * w + x + y + distinct) K3-value K4-value ⟩
  w * w + w * w + centred + centred + distinct
    ≡⟨ arrange′ (w * w) centred distinct ⟩
  2 * (w * w) + 2 * centred + distinct ∎
  where
  open ≡-Reasoning
  arrange : ∀ a b c d x w → a + b + c + d + x + w ≡ a + (b + w) + c + d + x
  arrange = solve-∀
  arrange′ : ∀ q m x → q + q + m + m + x ≡ 2 * q + 2 * m + x
  arrange′ = solve-∀
