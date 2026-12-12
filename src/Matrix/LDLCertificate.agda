{-# OPTIONS --safe --without-K #-}
-- LDLᵀ certificates of positive semidefiniteness.
--
-- Let G be an n × n matrix over an ordered commutative ring. A certificate
-- is a matrix L and weights d with
--   G(i, k) = Σⱼ L(i, j)·dⱼ·L(k, j)        (G = L·diag(d)·Lᵀ, checkable
--                                           entrywise by exact arithmetic),
-- and dⱼ ≥ 0. Then for every x
--   xᵀGx = Σⱼ dⱼ·(Σᵢ xᵢL(i, j))²                                (`quadratic`),
--   0 ≤ xᵀGx                                                    (`psd`).
-- L need not be triangular, and the certificate is untrusted: an exact
-- LDLᵀ factorization over ℚ produces one, and only the identity and the
-- signs of d are checked.
-- Reference: G. H. Golub, C. F. Van Loan, Matrix Computations, 4th ed.
-- (2013) (LDLᵀ factorization); `Rational.SOS` is the univariate
-- polynomial analogue.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Matrix.LDLCertificate {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x)) where

open CommutativeRing R
open Ordered O
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-comm)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

-- xᵀ G x.
form : ∀ {n} → (Fin n → Fin n → Carrier) → (Fin n → Carrier) → Carrier
form {n} G x = sum (λ i → sum (λ k → x i * G i k * x k))

module _ {n} (G L : Fin n → Fin n → Carrier) (d : Fin n → Carrier)
  (factor : ∀ i k → G i k ≈ sum (λ j → L i j * d j * L k j)) where

  private
    y : (Fin n → Carrier) → Fin n → Carrier
    y x j = sum (λ i → x i * L i j)

  quadratic : ∀ x → form G x ≈ sum (λ j → d j * (y x j * y x j))
  quadratic x = begin
    sum (λ i → sum (λ k → x i * G i k * x k))
      ≈⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {n} (λ k → trans (*-congʳ (*-congˡ (factor i k)))
           (trans (*-congʳ (*-distribˡ-sum {n} (x i) (λ j → L i j * d j * L k j))) (*-distribʳ-sum {n} (x k) (λ j → x i * (L i j * d j * L k j)))))) ⟩
    sum (λ i → sum (λ k → sum (λ j → x i * (L i j * d j * L k j) * x k)))
      ≈⟨ sum-cong-≋ {n} (λ i → ∑-comm {n} {n} _) ⟩
    sum (λ i → sum (λ j → sum (λ k → x i * (L i j * d j * L k j) * x k)))
      ≈⟨ ∑-comm {n} {n} _ ⟩
    sum (λ j → sum (λ i → sum (λ k → x i * (L i j * d j * L k j) * x k)))
      ≈⟨ sum-cong-≋ {n} (λ j → sum-cong-≋ {n} (λ i → sum-cong-≋ {n} (λ k →
           solve 6 (λ a b e f g h → a :* (b :* e :* f) :* g := e :* ((a :* b) :* (g :* f))) refl (x i) (L i j) (d j) (L k j) (x k) 0#))) ⟩
    sum (λ j → sum (λ i → sum (λ k → d j * ((x i * L i j) * (x k * L k j)))))
      ≈⟨ sum-cong-≋ {n} row ⟩
    sum (λ j → d j * (y x j * y x j)) ∎
    where
    -- (Σ a)(Σ b) = Σᵢ Σₖ aᵢbₖ.
    prod-sums : ∀ (a b : Fin n → Carrier) → sum a * sum b ≈ sum (λ i → sum (λ k → a i * b k))
    prod-sums a b = trans (*-distribʳ-sum (sum b) a) (sum-cong-≋ {n} (λ i → *-distribˡ-sum (a i) b))
    row : ∀ j → sum (λ i → sum (λ k → d j * ((x i * L i j) * (x k * L k j)))) ≈ d j * (y x j * y x j)
    row j = trans (sum-cong-≋ {n} (λ i → sym (*-distribˡ-sum (d j) (λ k → (x i * L i j) * (x k * L k j)))))
      (trans (sym (*-distribˡ-sum (d j) (λ i → sum (λ k → (x i * L i j) * (x k * L k j)))))
        (*-congˡ (sym (prod-sums (λ i → x i * L i j) (λ k → x k * L k j)))))

  psd : (∀ j → 0# ≤ d j) → ∀ x → 0# ≤ form G x
  psd d-nonneg x = ≤-trans (sum-nonneg (λ j → mul-nonneg (d-nonneg j) (square-nonneg (y x j)))) (≤-reflexive (sym (quadratic x)))
    where
    open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
    open Properties O using (≤-refl)
    sum-nonneg : ∀ {m} {f : Fin m → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
    sum-nonneg {zero} h = ≤-refl
    sum-nonneg {suc m} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h F.zero) (sum-nonneg (λ i → h (F.suc i))))
    mul-nonneg : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a * b
    mul-nonneg {a} ha hb = ≤-trans (≤-reflexive (sym (zeroʳ a))) (*-mono-nonneg ha hb)
