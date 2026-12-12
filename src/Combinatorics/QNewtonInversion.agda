{-# OPTIONS --safe --without-K #-}
-- Inverting the q-Newton expansion.
--
-- `Combinatorics.QNewton.power` writes xⁿ = Σ_k [n, k]_q·N_k(x) with
-- N_k(x) = ∏_{l<k} (x − qˡ). Conversely N_n(x) = Σ_k e(n, k)·xᵏ, where
--   e(0, 0) = 1,  e(n+1, k) = e(n, k−1) − qⁿ·e(n, k)   (`e`, `e-step`)
-- are the signed elementary symmetric functions of 1, q, …, q^(n−1).
-- The two coefficient matrices are inverse:
--   Σ_{j ≤ n} [n, j]_q·e(j, k) = [n = k]                        (`inversion`).
-- Proof: M(n, k) = Σ_j [n, j]·e(j, k) satisfies M(n+1, k) = M(n, k−1):
-- with W = Σ_j qʲ[n, j]e(j, k), the q-Pascal rule contributes +W and the
-- recurrence of e contributes −W. At q = 1 this inverts the binomial
-- matrix against (−1)^{n−k}C(n, k). This is the q-analogue of
-- `Combinatorics.StirlingInversion.inversion`.
-- Reference: G. E. Andrews, The Theory of Partitions (1976), Ch. 3
-- (q-binomial theorem); Gasper–Rahman, Basic Hypergeometric Series, §1.3.
open import Algebra.Bundles using (CommutativeRing)
module Combinatorics.QNewtonInversion {c ℓ} (R : CommutativeRing c ℓ) (q : CommutativeRing.Carrier R) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Combinatorics.QBinomial commutativeSemiring q using (binom; binom-zero; binom-vanish)
open import Combinatorics.QNewton R q using (up)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

e : ℕ → ℕ → Carrier
e zero zero = 1#
e zero (suc k) = 0#
e (suc n) zero = - (q ^ n * e n 0)
e (suc n) (suc k) = e n k - q ^ n * e n (suc k)

-- e(n, k − 1), with e(n, −1) = 0.
e↓ : ℕ → ℕ → Carrier
e↓ n zero = 0#
e↓ n (suc k) = e n k

e-step : ∀ n k → e (suc n) k ≈ e↓ n k - q ^ n * e n k
e-step n zero = sym (+-identityˡ _)
e-step n (suc k) = refl

[_≟_] : ℕ → ℕ → Carrier
[ zero ≟ zero ] = 1#
[ zero ≟ suc k ] = 0#
[ suc n ≟ zero ] = 0#
[ suc n ≟ suc k ] = [ n ≟ k ]

M : ℕ → ℕ → Carrier
M n k = up n (λ j → binom n j * e j k)

private
  up-cong : ∀ m {f g : ℕ → Carrier} → (∀ k → f k ≈ g k) → up m f ≈ up m g
  up-cong zero h = h 0
  up-cong (suc m) h = +-cong (up-cong m h) (h (suc m))

  up-+ : ∀ m (f g : ℕ → Carrier) → up m (λ k → f k + g k) ≈ up m f + up m g
  up-+ zero f g = refl
  up-+ (suc m) f g = trans (+-congʳ (up-+ m f g)) (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl (up m f) (up m g) _ _)

  up-- : ∀ m (f g : ℕ → Carrier) → up m (λ k → f k - g k) ≈ up m f - up m g
  up-- zero f g = refl
  up-- (suc m) f g = trans (+-congʳ (up-- m f g)) (solve 4 (λ a b c d → (a :- b) :+ (c :- d) := (a :+ c) :- (b :+ d)) refl (up m f) (up m g) _ _)

  up-shift : ∀ m (f : ℕ → Carrier) → up (suc m) f ≈ f 0 + up m (λ k → f (suc k))
  up-shift zero f = refl
  up-shift (suc m) f = trans (+-congʳ (up-shift m f)) (+-assoc (f 0) _ _)

  up-zero : ∀ m → up m (λ _ → 0#) ≈ 0#
  up-zero zero = refl
  up-zero (suc m) = trans (+-identityʳ _) (up-zero m)

  M↓ : ℕ → ℕ → Carrier
  M↓ n zero = 0#
  M↓ n (suc k) = M n k

  first : ∀ n k → up n (λ j → binom n j * e↓ j k) ≈ M↓ n k
  first n zero = trans (up-cong n (λ j → zeroʳ (binom n j))) (up-zero n)
  first n (suc k) = refl

step : ∀ n k → M (suc n) k ≈ M↓ n k
step n k = begin
  up (suc n) (λ j → binom (suc n) j * e j k)
    ≈⟨ up-shift n _ ⟩
  1# * e 0 k + up n (λ j → (binom n j + q ^ suc j * binom n (suc j)) * e (suc j) k)
    ≈⟨ +-congˡ (trans (up-cong n split) (up-+ n _ _)) ⟩
  1# * e 0 k + (up n (λ j → binom n j * e↓ j k - W j) + up n (λ j → W (suc j)))
    ≈⟨ +-congˡ (+-congʳ (up-- n _ _)) ⟩
  1# * e 0 k + ((up n (λ j → binom n j * e↓ j k) - up n W) + up n (λ j → W (suc j)))
    ≈⟨ +-congˡ (+-congˡ tail) ⟩
  1# * e 0 k + ((up n (λ j → binom n j * e↓ j k) - up n W) + (up n W - W 0))
    ≈⟨ solve 4 (λ h a s w → h :+ ((a :- s) :+ (s :- w)) := a :+ (h :- w)) refl (1# * e 0 k) (up n (λ j → binom n j * e↓ j k)) (up n W) (W 0) ⟩
  up n (λ j → binom n j * e↓ j k) + (1# * e 0 k - W 0)
    ≈⟨ +-congˡ (trans (-‿cong-helper) (-‿inverseʳ _)) ⟩
  up n (λ j → binom n j * e↓ j k) + 0#
    ≈⟨ trans (+-identityʳ _) (first n k) ⟩
  M↓ n k ∎
  where
  W : ℕ → Carrier
  W j = q ^ j * (binom n j * e j k)
  split : ∀ j → (binom n j + q ^ suc j * binom n (suc j)) * e (suc j) k ≈ (binom n j * e↓ j k - W j) + W (suc j)
  split j = trans (distribʳ _ _ _) (+-cong
    (trans (*-congˡ (e-step j k)) (solve 4 (λ b d p f → b :* (d :- p :* f) := b :* d :- p :* (b :* f)) refl (binom n j) (e↓ j k) (q ^ j) (e j k)))
    (trans (*-congʳ refl) (solve 3 (λ p b f → p :* b :* f := p :* (b :* f)) refl (q ^ suc j) (binom n (suc j)) (e (suc j) k))))
  -- Σ_{j<n} W(j+1) = Σ_{j≤n} W(j) − W(0), since W(n+1) = 0.
  tail : up n (λ j → W (suc j)) ≈ up n W - W 0
  tail = begin
    up n (λ j → W (suc j))
      ≈⟨ solve 2 (λ a t → t := (a :+ t) :- a) refl (W 0) _ ⟩
    (W 0 + up n (λ j → W (suc j))) - W 0
      ≈⟨ +-congʳ (sym (up-shift n W)) ⟩
    (up n W + W (suc n)) - W 0
      ≈⟨ +-congʳ (trans (+-congˡ top) (+-identityʳ _)) ⟩
    up n W - W 0 ∎
    where
    top : W (suc n) ≈ 0#
    top = trans (*-congˡ (trans (*-congʳ (binom-vanish n (suc n) (ℕP.n<1+n n))) (zeroˡ _))) (zeroʳ _)
  -- 1·e(0, k) = q⁰·[n, 0]·e(0, k).
  -‿cong-helper : 1# * e 0 k - W 0 ≈ W 0 - W 0
  -‿cong-helper = +-congʳ (sym (trans (*-identityˡ _) (*-congʳ (binom-zero n))))

inversion : ∀ n k → M n k ≈ [ n ≟ k ]
inversion zero zero = *-identityˡ 1#
inversion zero (suc k) = zeroʳ 1#
inversion (suc n) zero = step n zero
inversion (suc n) (suc k) = trans (step n (suc k)) (inversion n k)

------------------------------------------------------------------------
-- The coefficients e expand the q-Newton basis in powers:
--   N_n(x) = Σ_{k ≤ n} e(n, k)·xᵏ                                 (`newton-power`).

open import Combinatorics.QNewton R q using (newton)

private
  e-vanish : ∀ n k → n ℕ.< k → e n k ≈ 0#
  e-vanish zero (suc k) _ = refl
  e-vanish (suc n) (suc k) (ℕ.s≤s n<k) = trans (+-cong (e-vanish n k n<k) (-‿cong (trans (*-congˡ (e-vanish n (suc k) (ℕP.m<n⇒m<1+n n<k))) (zeroʳ _))))
    (trans (+-identityˡ _) (-0≈0))
    where
    -0≈0 : - 0# ≈ 0#
    -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

  up-*ˡ : ∀ m a (f : ℕ → Carrier) → up m (λ k → a * f k) ≈ a * up m f
  up-*ˡ zero a f = refl
  up-*ˡ (suc m) a f = trans (+-congʳ (up-*ˡ m a f)) (sym (distribˡ a (up m f) _))

newton-power : ∀ n x → newton n x ≈ up n (λ k → e n k * x ^ k)
newton-power zero x = sym (*-identityʳ 1#)
newton-power (suc n) x = begin
  newton n x * (x - Q)
    ≈⟨ *-congʳ (newton-power n x) ⟩
  up n (λ k → e n k * x ^ k) * (x - Q)
    ≈⟨ trans (*-comm _ _) (trans (sym (up-*ˡ n (x - Q) _)) (up-cong n split)) ⟩
  up n (λ k → e n k * x ^ suc k - Q * (e n k * x ^ k))
    ≈⟨ up-- n _ _ ⟩
  A - B
    ≈⟨ +-congˡ (-‿cong B-shift) ⟩
  A - (Q * (e n 0 * x ^ 0) + up n (λ k → Q * (e n (suc k) * x ^ suc k)))
    ≈⟨ solve 3 (λ a h t → a :- (h :+ t) := (:- h) :+ (a :- t)) refl A _ _ ⟩
  - (Q * (e n 0 * x ^ 0)) + (A - up n (λ k → Q * (e n (suc k) * x ^ suc k)))
    ≈⟨ +-cong head (trans (sym (up-- n _ _)) (up-cong n coeff)) ⟩
  e (suc n) 0 * x ^ 0 + up n (λ k → e (suc n) (suc k) * x ^ suc k)
    ≈⟨ sym (up-shift n (λ k → e (suc n) k * x ^ k)) ⟩
  up (suc n) (λ k → e (suc n) k * x ^ k) ∎
  where
  Q = q ^ n
  A = up n (λ k → e n k * x ^ suc k)
  B = up n (λ k → Q * (e n k * x ^ k))
  split : ∀ k → (x - Q) * (e n k * x ^ k) ≈ e n k * x ^ suc k - Q * (e n k * x ^ k)
  split k = solve 4 (λ x p c t → (x :- p) :* (c :* t) := c :* (x :* t) :- p :* (c :* t)) refl x Q (e n k) (x ^ k)
  B-shift : B ≈ Q * (e n 0 * x ^ 0) + up n (λ k → Q * (e n (suc k) * x ^ suc k))
  B-shift = trans (sym (+-identityʳ B)) (trans (+-congˡ (sym top)) (up-shift n (λ k → Q * (e n k * x ^ k))))
    where
    top : Q * (e n (suc n) * x ^ suc n) ≈ 0#
    top = trans (*-congˡ (trans (*-congʳ (e-vanish n (suc n) (ℕP.n<1+n n))) (zeroˡ _))) (zeroʳ _)
  head : - (Q * (e n 0 * x ^ 0)) ≈ e (suc n) 0 * x ^ 0
  head = solve 3 (λ p c t → :- (p :* (c :* t)) := (:- (p :* c)) :* t) refl Q (e n 0) (x ^ 0)
  coeff : ∀ k → e n k * x ^ suc k - Q * (e n (suc k) * x ^ suc k) ≈ e (suc n) (suc k) * x ^ suc k
  coeff k = solve 4 (λ a p b t → a :* t :- p :* (b :* t) := (a :- p :* b) :* t) refl (e n k) Q (e n (suc k)) (x ^ suc k)

------------------------------------------------------------------------
-- Closed form: e(k + j, k) = (−1)ʲ·q^(j(j−1)/2)·[k + j, k]_q     (`e-closed`),
-- the coefficients of ∏_{l<n} (x − qˡ) (Gauss). Proof by lexicographic
-- induction on (k, j) with the first q-Pascal rule; the exponents match
-- because (k + j + 1) + j(j−1)/2 = (j + j(j−1)/2) + (k + 1).

open import Combinatorics.QBinomial commutativeSemiring q using (tri)
open import Combinatorics.QBinomialSymmetry commutativeSemiring q using (diagonal)
open import Algebra.Properties.Semiring.Exp semiring using (^-homo-*)

sgn : ℕ → Carrier
sgn zero = 1#
sgn (suc j) = - sgn j

private
  e-diagonal : ∀ n → e n n ≈ 1#
  e-diagonal zero = refl
  e-diagonal (suc n) = trans (+-cong (e-diagonal n) (-‿cong (trans (*-congˡ (e-vanish n (suc n) (ℕP.n<1+n n))) (zeroʳ _))))
    (trans (+-congˡ (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))) (+-identityʳ 1#))

e-closed : ∀ k j → e (k ℕ.+ j) k ≈ sgn j * (q ^ tri j * binom (k ℕ.+ j) k)
e-closed k zero = begin
  e (k ℕ.+ 0) k
    ≈⟨ reflexive (Relation.Binary.PropositionalEquality.cong (λ n → e n k) (ℕP.+-identityʳ k)) ⟩
  e k k
    ≈⟨ e-diagonal k ⟩
  1#
    ≈⟨ sym (trans (*-identityˡ _) (trans (*-identityˡ _) (trans (reflexive (Relation.Binary.PropositionalEquality.cong (λ n → binom n k) (ℕP.+-identityʳ k))) (diagonal k)))) ⟩
  sgn 0 * (q ^ tri 0 * binom (k ℕ.+ 0) k) ∎
  where import Relation.Binary.PropositionalEquality
e-closed zero (suc j) = begin
  - (q ^ j * e j 0)
    ≈⟨ -‿cong (*-congˡ (e-closed 0 j)) ⟩
  - (q ^ j * (sgn j * (q ^ tri j * binom j 0)))
    ≈⟨ -‿cong (*-congˡ (*-congˡ (*-congˡ (binom-zero j)))) ⟩
  - (q ^ j * (sgn j * (q ^ tri j * 1#)))
    ≈⟨ solve 4 (λ a s b o → :- (a :* (s :* (b :* o))) := (:- s) :* ((a :* b) :* o)) refl (q ^ j) (sgn j) (q ^ tri j) 1# ⟩
  - sgn j * ((q ^ j * q ^ tri j) * 1#)
    ≈⟨ *-congˡ (*-congʳ (sym (^-homo-* q j (tri j)))) ⟩
  - sgn j * (q ^ tri (suc j) * binom (suc j) 0) ∎
e-closed (suc k) (suc j) = begin
  e m k - q ^ m * e m (suc k)
    ≈⟨ +-cong (e-closed k (suc j)) (-‿cong (*-congˡ ih₂)) ⟩
  sgn (suc j) * (q ^ tri (suc j) * binom m k) - q ^ m * (sgn j * (q ^ tri j * binom m (suc k)))
    ≈⟨ solve 6 (λ s t b p u c → (:- s) :* (t :* b) :- p :* (s :* (u :* c)) := (:- s) :* (t :* b) :+ (:- s) :* ((p :* u) :* c)) refl
         (sgn j) (q ^ tri (suc j)) (binom m k) (q ^ m) (q ^ tri j) (binom m (suc k)) ⟩
  sgn (suc j) * (q ^ tri (suc j) * binom m k) + sgn (suc j) * ((q ^ m * q ^ tri j) * binom m (suc k))
    ≈⟨ +-congˡ (*-congˡ (*-congʳ exponent)) ⟩
  sgn (suc j) * (q ^ tri (suc j) * binom m k) + sgn (suc j) * ((q ^ tri (suc j) * q ^ suc k) * binom m (suc k))
    ≈⟨ solve 5 (λ s t b r c → s :* (t :* b) :+ s :* ((t :* r) :* c) := s :* (t :* (b :+ r :* c))) refl
         (sgn (suc j)) (q ^ tri (suc j)) (binom m k) (q ^ suc k) (binom m (suc k)) ⟩
  sgn (suc j) * (q ^ tri (suc j) * binom (suc m) (suc k)) ∎
  where
  m = k ℕ.+ suc j
  ih₂ : e m (suc k) ≈ sgn j * (q ^ tri j * binom m (suc k))
  ih₂ = Relation.Binary.PropositionalEquality.subst (λ n → e n (suc k) ≈ sgn j * (q ^ tri j * binom n (suc k)))
          (Relation.Binary.PropositionalEquality.sym (ℕP.+-suc k j)) (e-closed (suc k) j)
    where import Relation.Binary.PropositionalEquality
  exponent : q ^ m * q ^ tri j ≈ q ^ tri (suc j) * q ^ suc k
  exponent = trans (sym (^-homo-* q m (tri j))) (trans (reflexive (Relation.Binary.PropositionalEquality.cong (q ^_) (arith k j))) (^-homo-* q (tri (suc j)) (suc k)))
    where
    import Relation.Binary.PropositionalEquality
    arith : ∀ k j → k ℕ.+ suc j ℕ.+ tri j Relation.Binary.PropositionalEquality.≡ j ℕ.+ tri j ℕ.+ suc k
    arith k j = solve-ℕ k j (tri j)
      where
      solve-ℕ : ∀ k j t → k ℕ.+ suc j ℕ.+ t Relation.Binary.PropositionalEquality.≡ j ℕ.+ t ℕ.+ suc k
      solve-ℕ = Data.Nat.Tactic.RingSolver.solve-∀
        where import Data.Nat.Tactic.RingSolver
