{-# OPTIONS --safe --without-K #-}
-- Closure laws for stochastic matrices and stationary vectors.
--
-- Over a commutative ring, with (π ⋆ M)(y) = Σₓ π(x)·M(x, y):
--   * (π ⋆ M) ⋆ N = π ⋆ (M·N)                                   (`⋆-assoc`);
--   * unit row sums are closed under products and affine
--     combinations tM + (1 − t)N                       (`rows-·`, `rows-mix`);
--   * if π ⋆ M = π and π ⋆ N = π, then π ⋆ (M·N) = π, π ⋆ Mᵏ = π and
--     π ⋆ (tM + (1 − t)N) = π              (`stationary-·`, `stationary-power`,
--                                           `stationary-mix`).
-- Nonnegativity plays no role; it is preserved separately.
-- Reference: D. A. Levin, Y. Peres, E. L. Wilmer, Markov Chains and Mixing
-- Times, 2nd ed. (2017), Chapter 1 (stationary distributions).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.StationaryLaws {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-comm; ∑-distrib-+)
open import Matrix.Base semiring using (Matrix; _·_; I; delta-right; delta-left)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; con)
open import Data.Integer.Base using (+_)

module _ {n : ℕ} where

  _⋆_ : (Fin n → Carrier) → Matrix n n → Fin n → Carrier
  (π ⋆ M) y = sum (λ x → π x * M x y)

  Rows : Matrix n n → Set ℓ
  Rows M = ∀ x → sum (λ y → M x y) ≈ 1#

  Stationary : (Fin n → Carrier) → Matrix n n → Set ℓ
  Stationary π M = ∀ y → (π ⋆ M) y ≈ π y

  power : ℕ → Matrix n n → Matrix n n
  power zero M = I
  power (suc k) M = M · power k M

  mix : Carrier → Matrix n n → Matrix n n → Matrix n n
  mix t M N x y = t * M x y + (1# - t) * N x y

  ⋆-assoc : ∀ π M N y → ((π ⋆ M) ⋆ N) y ≈ (π ⋆ (M · N)) y
  ⋆-assoc π M N y = begin
    sum (λ z → sum (λ x → π x * M x z) * N z y)
      ≈⟨ sum-cong-≋ {n} (λ z → *-distribʳ-sum (N z y) (λ x → π x * M x z)) ⟩
    sum (λ z → sum (λ x → π x * M x z * N z y))
      ≈⟨ ∑-comm {n} {n} _ ⟩
    sum (λ x → sum (λ z → π x * M x z * N z y))
      ≈⟨ sum-cong-≋ {n} (λ x → trans (sum-cong-≋ {n} (λ z → *-assoc (π x) (M x z) (N z y))) (sym (*-distribˡ-sum (π x) (λ z → M x z * N z y)))) ⟩
    sum (λ x → π x * (M · N) x y) ∎

  rows-· : ∀ M N → Rows M → Rows N → Rows (M · N)
  rows-· M N rM rN x = begin
    sum (λ y → sum (λ z → M x z * N z y))
      ≈⟨ ∑-comm {n} {n} _ ⟩
    sum (λ z → sum (λ y → M x z * N z y))
      ≈⟨ sum-cong-≋ {n} (λ z → trans (sym (*-distribˡ-sum (M x z) (N z))) (trans (*-congˡ (rN z)) (*-identityʳ _))) ⟩
    sum (λ z → M x z)
      ≈⟨ rM x ⟩
    1# ∎

  rows-mix : ∀ t M N → Rows M → Rows N → Rows (mix t M N)
  rows-mix t M N rM rN x = begin
    sum (λ y → t * M x y + (1# - t) * N x y)
      ≈⟨ ∑-distrib-+ {n} _ _ ⟩
    sum (λ y → t * M x y) + sum (λ y → (1# - t) * N x y)
      ≈⟨ +-cong (trans (sym (*-distribˡ-sum {n} t (M x))) (*-congˡ (rM x))) (trans (sym (*-distribˡ-sum {n} (1# - t) (N x))) (*-congˡ (rN x))) ⟩
    t * 1# + (1# - t) * 1#
      ≈⟨ solve 1 (λ t → t :* con (+ 1) :+ (con (+ 1) :- t) :* con (+ 1) := con (+ 1)) refl t ⟩
    1# ∎

  stationary-· : ∀ π M N → Stationary π M → Stationary π N → Stationary π (M · N)
  stationary-· π M N sM sN y = begin
    (π ⋆ (M · N)) y           ≈⟨ sym (⋆-assoc π M N y) ⟩
    ((π ⋆ M) ⋆ N) y           ≈⟨ sum-cong-≋ {n} (λ z → *-congʳ (sM z)) ⟩
    (π ⋆ N) y                 ≈⟨ sN y ⟩
    π y ∎

  stationary-identity : ∀ π → Stationary π I
  stationary-identity π y = delta-right y π

  stationary-power : ∀ π M → Stationary π M → ∀ k → Stationary π (power k M)
  stationary-power π M sM zero = stationary-identity π
  stationary-power π M sM (suc k) = stationary-· π M (power k M) sM (stationary-power π M sM k)

  stationary-mix : ∀ π t M N → Stationary π M → Stationary π N → Stationary π (mix t M N)
  stationary-mix π t M N sM sN y = begin
    sum (λ x → π x * (t * M x y + (1# - t) * N x y))
      ≈⟨ sum-cong-≋ {n} (λ x → solve 5 (λ p t m s q → p :* (t :* m :+ s :* q) := t :* (p :* m) :+ s :* (p :* q)) refl (π x) t (M x y) (1# - t) (N x y)) ⟩
    sum (λ x → t * (π x * M x y) + (1# - t) * (π x * N x y))
      ≈⟨ ∑-distrib-+ {n} _ _ ⟩
    sum (λ x → t * (π x * M x y)) + sum (λ x → (1# - t) * (π x * N x y))
      ≈⟨ +-cong (trans (sym (*-distribˡ-sum {n} t (λ x → π x * M x y))) (*-congˡ (sM y))) (trans (sym (*-distribˡ-sum {n} (1# - t) (λ x → π x * N x y))) (*-congˡ (sN y))) ⟩
    t * π y + (1# - t) * π y
      ≈⟨ solve 2 (λ t p → t :* p :+ (con (+ 1) :- t) :* p := p) refl t (π y) ⟩
    π y ∎

  rows-identity : Rows I
  rows-identity x = trans (sum-cong-≋ {n} (λ y → sym (*-identityʳ (I x y)))) (delta-left x (λ _ → 1#))

  rows-power : ∀ M → Rows M → ∀ k → Rows (power k M)
  rows-power M rM zero = rows-identity
  rows-power M rM (suc k) = rows-· M (power k M) rM (rows-power M rM k)
