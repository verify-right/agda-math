{-# OPTIONS --safe --without-K #-}
-- Accept–reject (Metropolis–Hastings) transition matrices over a
-- commutative ring.
--
-- For a proposal q and an acceptance a on n states,
--   M x y = q x y · a x y + δ_xy · (1 − Σ_z q x z · a x z)   (`matrix`).
-- Results:
--   * every row of M sums to 1                              (`row-sum`);
--   * detailed balance of the accepted flow, π_x q_xy a_xy = π_y q_yx a_yx,
--     gives detailed balance of M                            (`reversible`);
--   * a reversible matrix with unit row sums fixes π: πM = π
--     (`reversible⇒stationary`, `stationary`).
-- No order, decidable equality or division is used: δ is the identity
-- matrix of `Matrix.Base`, and nonnegativity is not part of the algebra.
-- Provenance:
--   TauCeti e84b508324fd0391cea732ce74fb4c3d597edc83,
--   TauCeti/Probability/Kernel/Matrix/AcceptReject.lean,
--   `TauCeti.sum_acceptRejectMatrix` (generalized from ℝ to commutative
--   rings). `reversible` and `stationary` are the standard detailed-balance
--   argument for Metropolis–Hastings chains (Levin, Peres and Wilmer,
--   *Markov Chains and Mixing Times*, 2nd ed., Proposition 1.20 and §3.2),
--   not ports of a TauCeti declaration.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.AcceptReject {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CSum

private variable n : ℕ

-- I is symmetric and lets a weight move across the diagonal.
I-sym : (x y : Fin n) → I x y P.≡ I y x
I-sym zero zero = P.refl
I-sym zero (suc y) = P.refl
I-sym (suc x) zero = P.refl
I-sym (suc x) (suc y) = I-sym x y

I-move : (x y : Fin n) (f : Fin n → Carrier) → I x y * f x ≈ I x y * f y
I-move zero zero f = refl
I-move zero (suc y) f = trans (zeroˡ _) (sym (zeroˡ _))
I-move (suc x) zero f = trans (zeroˡ _) (sym (zeroˡ _))
I-move (suc x) (suc y) f = I-move x y (λ z → f (suc z))

module _ (q a : Matrix n n) where

  flow : Matrix n n
  flow x y = q x y * a x y

  reject : Fin n → Carrier
  reject x = 1# - sum (flow x)

  matrix : Matrix n n
  matrix x y = flow x y + I x y * reject x

  row-sum : ∀ x → sum (matrix x) ≈ 1#
  row-sum x = begin
    sum (matrix x)                                 ≈⟨ CSum.∑-distrib-+ (flow x) (λ y → I x y * reject x) ⟩
    sum (flow x) + sum (λ y → I x y * reject x)    ≈⟨ +-cong refl (delta-left x (λ _ → reject x)) ⟩
    sum (flow x) + (1# - sum (flow x))             ≈⟨ +-comm _ _ ⟩
    (1# - sum (flow x)) + sum (flow x)             ≈⟨ +-assoc _ _ _ ⟩
    1# + (- sum (flow x) + sum (flow x))           ≈⟨ +-cong refl (-‿inverseˡ _) ⟩
    1# + 0#                                        ≈⟨ +-identityʳ _ ⟩
    1#                                             ∎

  -- Detailed balance of the flow implies detailed balance of M.
  reversible : (π : Fin n → Carrier) →
    (∀ x y → π x * flow x y ≈ π y * flow y x) →
    ∀ x y → π x * matrix x y ≈ π y * matrix y x
  reversible π h x y = begin
    π x * (flow x y + I x y * reject x)              ≈⟨ distribˡ _ _ _ ⟩
    π x * flow x y + π x * (I x y * reject x)        ≈⟨ +-cong (h x y) (diag x y) ⟩
    π y * flow y x + π y * (I y x * reject y)        ≈⟨ distribˡ _ _ _ ⟨
    π y * (flow y x + I y x * reject y)              ∎
    where
    g : Fin n → Carrier
    g z = π z * reject z
    diag : ∀ x y → π x * (I x y * reject x) ≈ π y * (I y x * reject y)
    diag x y = begin
      π x * (I x y * reject x)  ≈⟨ *-cong refl (*-comm _ _) ⟩
      π x * (reject x * I x y)  ≈⟨ *-assoc _ _ _ ⟨
      g x * I x y               ≈⟨ *-comm _ _ ⟩
      I x y * g x               ≈⟨ I-move x y g ⟩
      I x y * g y               ≈⟨ *-cong (reflexive (I-sym x y)) refl ⟩
      I y x * g y               ≈⟨ *-comm _ _ ⟩
      g y * I y x               ≈⟨ *-assoc _ _ _ ⟩
      π y * (reject y * I y x)  ≈⟨ *-cong refl (*-comm _ _) ⟩
      π y * (I y x * reject y)  ∎

-- A reversible matrix with unit row sums is stationary: Σ_x π_x M_xy = π_y.
reversible⇒stationary : (M : Matrix n n) (π : Fin n → Carrier) →
  (∀ x → sum (M x) ≈ 1#) → (∀ x y → π x * M x y ≈ π y * M y x) →
  ∀ y → sum (λ x → π x * M x y) ≈ π y
reversible⇒stationary {n} M π rows h y = begin
  sum (λ x → π x * M x y)   ≈⟨ sum-cong-≋ {n} (λ x → h x y) ⟩
  sum (λ x → π y * M y x)   ≈⟨ *-distribˡ-sum {n} (π y) (M y) ⟨
  π y * sum (M y)           ≈⟨ *-cong refl (rows y) ⟩
  π y * 1#                  ≈⟨ *-identityʳ _ ⟩
  π y                       ∎

stationary : (q a : Matrix n n) (π : Fin n → Carrier) →
  (∀ x y → π x * flow q a x y ≈ π y * flow q a y x) →
  ∀ y → sum (λ x → π x * matrix q a x y) ≈ π y
stationary q a π h = reversible⇒stationary (matrix q a) π (row-sum q a) (reversible q a π h)
