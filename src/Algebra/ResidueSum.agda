{-# OPTIONS --safe --without-K #-}
-- Sums of residues at simple poles (Lagrange weights).
--
-- Let x₀, …, x_m be nodes in a commutative ring whose differences are
-- invertible, with chosen inverses ιᵢⱼ·(xᵢ − xⱼ) ≈ 1 for i ≠ j. The weight
-- wᵢ = ∏_{j≠i} ιᵢⱼ is the inverse of Dᵢ = ∏_{j≠i}(xᵢ − xⱼ), the value at
-- xᵢ of the derivative of ∏ⱼ(X − xⱼ) (`weight-inverse`). For a polynomial
-- F of degree ≤ m with coefficients c₀, …, c_m,
--   Σᵢ F(xᵢ)·wᵢ ≈ c_m                        (`residue-top`),
-- and the sum vanishes when deg F < m (`residue-low`): the residues of
-- F/∏(X − xⱼ) add up to the coefficient of X^m. Adding a further node c
-- gives the barycentric form
--   Σᵢ F(xᵢ)·wᵢ/(xᵢ − c) ≈ −F(c)·∏ⱼ 1/(c − xⱼ)   (`residue-extra`).
-- The proof avoids polynomials. For the power sums Tₖ = Σᵢ xᵢᵏwᵢ,
-- removing node 0 gives T_{k+1} = x₀Tₖ + Tₖ(x₁, …) (`shift`); the same
-- for node 1, through the swap of the first two nodes (`swap`), gives
-- (x₀ − x₁)Tₖ = Tₖ(x₀, x₂, …) − Tₖ(x₁, x₂, …), which vanishes for k < m
-- by induction (`power-sums`).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/ResidueSums.lean,
--   `New.DiscreteSeries.sum_eval_div_eval_derivative_nodal`,
--   `sum_eval_div_sub_mul_eval_derivative_nodal` (constructive
--   counterpart over a commutative ring with explicit inverses, for any F
--   of degree ≤ m rather than monic F; `eval_derivative_nodal` is replaced
--   by the definition of Dᵢ; the sign lemmas are not ported). The
--   underlying identity is Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Lagrange.lean, `Lagrange.coeff_eq_sum`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ResidueSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ)
open import Data.Fin.Properties using (suc-injective; toℕ-fromℕ; toℕ<n)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties as NP using ()
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Definitions.RawSemiring (Algebra.Bundles.Semiring.rawSemiring semiring) using (_^_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-comm; ∑-distrib-+)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
import Algebra.Bundles

product : ∀ {n} → (Fin n → Carrier) → Carrier
product {ℕ.zero} g = 1#
product {ℕ.suc n} g = g zero * product (λ j → g (suc j))

-- ∏_{j≠i} f j.
except : ∀ {n} → (Fin n → Carrier) → Fin n → Carrier
except {ℕ.suc n} f zero = product (λ j → f (suc j))
except {ℕ.suc n} f (suc i) = f zero * except (λ j → f (suc j)) i

private
  product-one : ∀ {n} (f : Fin n → Carrier) → (∀ j → f j ≈ 1#) → product f ≈ 1#
  product-one {ℕ.zero} f h = refl
  product-one {ℕ.suc n} f h = trans (*-cong (h zero) (product-one (λ j → f (suc j)) (λ j → h (suc j)))) (*-identityˡ 1#)

  product-* : ∀ {n} (f g : Fin n → Carrier) → product f * product g ≈ product (λ j → f j * g j)
  product-* {ℕ.zero} f g = *-identityˡ 1#
  product-* {ℕ.suc n} f g = trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (f zero) _ (g zero) _)
    (*-congˡ (product-* (λ j → f (suc j)) (λ j → g (suc j))))

  except-* : ∀ {n} (f g : Fin n → Carrier) i → except f i * except g i ≈ except (λ j → f j * g j) i
  except-* {ℕ.suc n} f g zero = product-* (λ j → f (suc j)) (λ j → g (suc j))
  except-* {ℕ.suc n} f g (suc i) = trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (f zero) _ (g zero) _)
    (*-congˡ (except-* (λ j → f (suc j)) (λ j → g (suc j)) i))

  except-one : ∀ {n} (f : Fin n → Carrier) i → (∀ j → j ≢ i → f j ≈ 1#) → except f i ≈ 1#
  except-one {ℕ.suc n} f zero h = product-one (λ j → f (suc j)) (λ j → h (suc j) (λ ()))
  except-one {ℕ.suc n} f (suc i) h = trans (*-cong (h zero (λ ())) (except-one (λ j → f (suc j)) i (λ j j≢i → h (suc j) (λ e → j≢i (suc-injective e)))))
    (*-identityˡ 1#)

------------------------------------------------------------------------
-- Nodes, inverses and weights

Inverses : ∀ {n} → (Fin n → Carrier) → (Fin n → Fin n → Carrier) → Set _
Inverses x ι = ∀ i j → i ≢ j → ι i j * (x i - x j) ≈ 1#

-- Dᵢ = ∏_{j≠i} (xᵢ − xⱼ) and the weight wᵢ = ∏_{j≠i} ιᵢⱼ.
D : ∀ {n} → (Fin n → Carrier) → Fin n → Carrier
D x i = except (λ j → x i - x j) i

weight : ∀ {n} → (Fin n → Fin n → Carrier) → Fin n → Carrier
weight ι i = except (ι i) i

weight-inverse : ∀ {n} (x : Fin n → Carrier) ι → Inverses x ι → ∀ i → weight ι i * D x i ≈ 1#
weight-inverse x ι inv i = trans (except-* (ι i) (λ j → x i - x j) i) (except-one _ i (λ j j≢i → inv i j (λ e → j≢i (P.sym e))))

-- Tₖ = Σᵢ xᵢᵏ·wᵢ.
T : ∀ {n} → ℕ → (Fin n → Carrier) → (Fin n → Fin n → Carrier) → Carrier
T k x ι = sum (λ i → x i ^ k * weight ι i)

tail : ∀ {n} → (Fin (ℕ.suc n) → Carrier) → Fin n → Carrier
tail x i = x (suc i)

tail₂ : ∀ {n} → (Fin (ℕ.suc n) → Fin (ℕ.suc n) → Carrier) → Fin n → Fin n → Carrier
tail₂ ι i j = ι (suc i) (suc j)

tail-inverses : ∀ {n} {x : Fin (ℕ.suc n) → Carrier} {ι} → Inverses x ι → Inverses (tail x) (tail₂ ι)
tail-inverses inv i j i≢j = inv (suc i) (suc j) (λ e → i≢j (suc-injective e))

-- Removing node 0.
shift : ∀ {n} k (x : Fin (ℕ.suc n) → Carrier) ι → Inverses x ι →
  T (ℕ.suc k) x ι ≈ x zero * T k x ι + T k (tail x) (tail₂ ι)
shift {n} k x ι inv = begin
  x₀ * x₀ ^ k * w₀ + sum (λ i → x (suc i) * x (suc i) ^ k * (ι (suc i) zero * w′ i))
    ≈⟨ +-congˡ (sum-cong-≋ term) ⟩
  x₀ * x₀ ^ k * w₀ + sum (λ i → x₀ * (x (suc i) ^ k * (ι (suc i) zero * w′ i)) + x (suc i) ^ k * w′ i)
    ≈⟨ +-congˡ (∑-distrib-+ {n} (λ i → x₀ * (x (suc i) ^ k * (ι (suc i) zero * w′ i))) (λ i → x (suc i) ^ k * w′ i)) ⟩
  x₀ * x₀ ^ k * w₀ + (sum (λ i → x₀ * (x (suc i) ^ k * (ι (suc i) zero * w′ i))) + T k (tail x) (tail₂ ι))
    ≈⟨ +-congˡ (+-congʳ (sym (*-distribˡ-sum {n} x₀ (λ i → x (suc i) ^ k * (ι (suc i) zero * w′ i))))) ⟩
  x₀ * x₀ ^ k * w₀ + (x₀ * sum (λ i → x (suc i) ^ k * (ι (suc i) zero * w′ i)) + T k (tail x) (tail₂ ι))
    ≈⟨ solve 4 (λ a b c d → a :+ (b :* c :+ d) := b :* c :+ d :+ a) refl _ x₀ _ _ ⟩
  x₀ * sum (λ i → x (suc i) ^ k * (ι (suc i) zero * w′ i)) + T k (tail x) (tail₂ ι) + x₀ * x₀ ^ k * w₀
    ≈⟨ solve 5 (λ a b c d e → a :* b :+ c :+ a :* d :* e := a :* (d :* e :+ b) :+ c) refl x₀ _ _ (x₀ ^ k) w₀ ⟩
  x₀ * T k x ι + T k (tail x) (tail₂ ι) ∎
  where
  x₀ = x zero
  w₀ = weight ι zero
  w′ = weight (tail₂ ι)
  term : ∀ i → x (suc i) * x (suc i) ^ k * (ι (suc i) zero * w′ i) ≈ x₀ * (x (suc i) ^ k * (ι (suc i) zero * w′ i)) + x (suc i) ^ k * w′ i
  term i = trans (solve 5 (λ y y′ a b c → y :* y′ :* (a :* b) := c :* (y′ :* (a :* b)) :+ y′ :* b :* (a :* (y :- c))) refl (x (suc i)) (x (suc i) ^ k) (ι (suc i) zero) (w′ i) x₀)
    (+-congˡ (trans (*-congˡ (inv (suc i) zero (λ ()))) (*-identityʳ _)))

-- Exchanging the first two nodes.
σ : ∀ {n} → Fin (ℕ.suc (ℕ.suc n)) → Fin (ℕ.suc (ℕ.suc n))
σ zero = suc zero
σ (suc zero) = zero
σ (suc (suc i)) = suc (suc i)

private
  σ-σ : ∀ {n} (i : Fin (ℕ.suc (ℕ.suc n))) → σ (σ i) ≡ i
  σ-σ zero = P.refl
  σ-σ (suc zero) = P.refl
  σ-σ (suc (suc i)) = P.refl

swap-inverses : ∀ {n} {x : Fin (ℕ.suc (ℕ.suc n)) → Carrier} {ι} → Inverses x ι →
  Inverses (λ i → x (σ i)) (λ i j → ι (σ i) (σ j))
swap-inverses inv i j i≢j = inv (σ i) (σ j) (λ e → i≢j (P.trans (P.sym (σ-σ i)) (P.trans (P.cong σ e) (σ-σ j))))

swap : ∀ {n} k (x : Fin (ℕ.suc (ℕ.suc n)) → Carrier) ι → T k (λ i → x (σ i)) (λ i j → ι (σ i) (σ j)) ≈ T k x ι
swap {n} k x ι = trans (+-congˡ (+-congˡ (sum-cong-≋ {n} (λ i → *-congˡ (x∙yz≈y∙xz (ι (suc (suc i)) (suc zero)) _ _)))))
  (solve 3 (λ a b c → a :+ (b :+ c) := b :+ (a :+ c)) refl _ _ _)
  where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)

private
  cancel : ∀ a b t u v i → i * (a - b) ≈ 1# → a * t + u ≈ b * t + v → u ≈ v → t ≈ 0#
  cancel a b t u v i inv e u≈v = begin
    t                                 ≈⟨ sym (trans (*-congʳ inv) (*-identityˡ t)) ⟩
    i * (a - b) * t                   ≈⟨ solve 6 (λ a b t u v i → i :* (a :- b) :* t := i :* ((a :* t :+ u) :- (b :* t :+ u))) refl a b t u v i ⟩
    i * ((a * t + u) - (b * t + u))   ≈⟨ *-congˡ (+-cong (trans e (+-congˡ (sym u≈v))) refl) ⟩
    i * ((b * t + u) - (b * t + u))   ≈⟨ *-congˡ (-‿inverseʳ (b * t + u)) ⟩
    i * 0#                            ≈⟨ zeroʳ i ⟩
    0#                                ∎

-- Tₖ = 0 for k < m and T_m = 1, for m + 1 nodes.
power-sums : ∀ m (x : Fin (ℕ.suc m) → Carrier) ι → Inverses x ι →
  (∀ k → k < m → T k x ι ≈ 0#) × T m x ι ≈ 1#
power-sums ℕ.zero x ι inv = (λ k ()) , trans (+-identityʳ _) (*-identityˡ 1#)
power-sums (ℕ.suc m) x ι inv = low , top
  where
  x′ = λ i → x (σ i)
  ι′ = λ i j → ι (σ i) (σ j)
  U = power-sums m (tail x) (tail₂ ι) (tail-inverses inv)
  V = power-sums m (tail x′) (tail₂ ι′) (tail-inverses (swap-inverses inv))

  same : ∀ k → k ℕ.≤ m → T k (tail x) (tail₂ ι) ≈ T k (tail x′) (tail₂ ι′)
  same k k≤m with NP.m≤n⇒m<n∨m≡n k≤m
  ... | inj₁ k<m = trans (proj₁ U k k<m) (sym (proj₁ V k k<m))
  ... | inj₂ P.refl = trans (proj₂ U) (sym (proj₂ V))

  low : ∀ k → k < ℕ.suc m → T k x ι ≈ 0#
  low k (s≤s k≤m) = cancel (x zero) (x (suc zero)) (T k x ι) _ _ (ι zero (suc zero)) (inv zero (suc zero) (λ ()))
    (begin
      x zero * T k x ι + T k (tail x) (tail₂ ι)   ≈⟨ sym (shift k x ι inv) ⟩
      T (ℕ.suc k) x ι                             ≈⟨ sym (swap (ℕ.suc k) x ι) ⟩
      T (ℕ.suc k) x′ ι′                           ≈⟨ shift k x′ ι′ (swap-inverses inv) ⟩
      x (suc zero) * T k x′ ι′ + T k (tail x′) (tail₂ ι′) ≈⟨ +-congʳ (*-congˡ (swap k x ι)) ⟩
      x (suc zero) * T k x ι + T k (tail x′) (tail₂ ι′) ∎)
    (same k k≤m)

  top : T (ℕ.suc m) x ι ≈ 1#
  top = begin
    T (ℕ.suc m) x ι                             ≈⟨ shift m x ι inv ⟩
    x zero * T m x ι + T m (tail x) (tail₂ ι)   ≈⟨ +-cong (*-congˡ (low m (s≤s NP.≤-refl))) (proj₂ U) ⟩
    x zero * 0# + 1#                            ≈⟨ trans (+-congʳ (zeroʳ _)) (+-identityˡ 1#) ⟩
    1#                                          ∎

------------------------------------------------------------------------
-- Polynomials of degree ≤ d

-- F(y) = Σ_{k≤d} cₖ yᵏ.
eval : (ℕ → Carrier) → ℕ → Carrier → Carrier
eval c d y = sum {ℕ.suc d} (λ k → c (toℕ k) * y ^ toℕ k)

private
  exchange : ∀ {n} c d (x : Fin n → Carrier) ι →
    sum (λ i → eval c d (x i) * weight ι i) ≈ sum {ℕ.suc d} (λ k → c (toℕ k) * T (toℕ k) x ι)
  exchange {n} c d x ι = begin
    sum (λ i → eval c d (x i) * weight ι i)
      ≈⟨ sum-cong-≋ {n} (λ i → *-distribʳ-sum {ℕ.suc d} (weight ι i) (λ k → c (toℕ k) * x i ^ toℕ k)) ⟩
    sum (λ i → sum {ℕ.suc d} (λ k → c (toℕ k) * x i ^ toℕ k * weight ι i))
      ≈⟨ ∑-comm {n} {ℕ.suc d} (λ i k → c (toℕ k) * x i ^ toℕ k * weight ι i) ⟩
    sum {ℕ.suc d} (λ k → sum (λ i → c (toℕ k) * x i ^ toℕ k * weight ι i))
      ≈⟨ sum-cong-≋ {ℕ.suc d} (λ k → trans (sum-cong-≋ {n} (λ i → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} (c (toℕ k)) (λ i → x i ^ toℕ k * weight ι i)))) ⟩
    sum {ℕ.suc d} (λ k → c (toℕ k) * T (toℕ k) x ι) ∎

  sum-zero : ∀ {n} (g : Fin n → Carrier) → (∀ k → g k ≈ 0#) → sum g ≈ 0#
  sum-zero {ℕ.zero} g h = refl
  sum-zero {ℕ.suc n} g h = trans (+-cong (h zero) (sum-zero (λ k → g (suc k)) (λ k → h (suc k)))) (+-identityˡ 0#)

  -- A sum whose terms below the last one vanish.
  pick : ∀ m (g : Fin (ℕ.suc m) → Carrier) → (∀ k → toℕ k < m → g k ≈ 0#) → sum g ≈ g (fromℕ m)
  pick ℕ.zero g h = +-identityʳ _
  pick (ℕ.suc m) g h = trans (+-cong (h zero (s≤s z≤n)) (pick m (λ k → g (suc k)) (λ k k<m → h (suc k) (s≤s k<m)))) (+-identityˡ _)

module _ {m} (x : Fin (ℕ.suc m) → Carrier) ι (inv : Inverses x ι) (c : ℕ → Carrier) where

  -- deg F = m: the residues add up to the top coefficient.
  residue-top : sum (λ i → eval c m (x i) * weight ι i) ≈ c m
  residue-top = begin
    sum (λ i → eval c m (x i) * weight ι i)          ≈⟨ exchange c m x ι ⟩
    sum {ℕ.suc m} (λ k → c (toℕ k) * T (toℕ k) x ι) ≈⟨ pick m (λ k → c (toℕ k) * T (toℕ k) x ι) (λ k k<m → trans (*-congˡ (proj₁ (power-sums m x ι inv) (toℕ k) k<m)) (zeroʳ _)) ⟩
    c (toℕ (fromℕ m)) * T (toℕ (fromℕ m)) x ι       ≈⟨ reflexive (P.cong (λ k → c k * T k x ι) (toℕ-fromℕ m)) ⟩
    c m * T m x ι                                   ≈⟨ trans (*-congˡ (proj₂ (power-sums m x ι inv))) (*-identityʳ (c m)) ⟩
    c m                                             ∎

  -- deg F < m: the residues add up to 0.
  residue-low : ∀ d → d < m → sum (λ i → eval c d (x i) * weight ι i) ≈ 0#
  residue-low d d<m = trans (exchange c d x ι) (sum-zero {ℕ.suc d} (λ k → c (toℕ k) * T (toℕ k) x ι) (λ k → trans (*-congˡ (proj₁ (power-sums m x ι inv) (toℕ k)
    (NP.≤-<-trans (NP.≤-pred (toℕ<n k)) d<m))) (zeroʳ _)))

-- An extra node y with inverses aᵢ of xᵢ − y and bⱼ of y − xⱼ:
-- Σᵢ F(xᵢ)·aᵢ·wᵢ ≈ −F(y)·∏ⱼ bⱼ for deg F ≤ m (m + 1 nodes).
residue-extra : ∀ {m} (x : Fin (ℕ.suc m) → Carrier) ι → Inverses x ι → ∀ c y (a b : Fin (ℕ.suc m) → Carrier) →
  (∀ i → a i * (x i - y) ≈ 1#) → (∀ j → b j * (y - x j) ≈ 1#) →
  sum (λ i → eval c m (x i) * (a i * weight ι i)) ≈ - (eval c m y * product b)
residue-extra {m} x ι inv c y a b ha hb = begin
  sum (λ i → eval c m (x i) * (a i * weight ι i))                            ≈⟨ sym (+-identityˡ _) ⟩
  0# + sum (λ i → eval c m (x i) * (a i * weight ι i))                       ≈⟨ +-congʳ (sym (-‿inverseˡ (eval c m y * product b))) ⟩
  - (eval c m y * product b) + eval c m y * product b + sum (λ i → eval c m (x i) * (a i * weight ι i)) ≈⟨ +-assoc _ _ _ ⟩
  - (eval c m y * product b) + (eval c m y * product b + sum (λ i → eval c m (x i) * (a i * weight ι i))) ≈⟨ +-congˡ all ⟩
  - (eval c m y * product b) + 0#                                            ≈⟨ +-identityʳ _ ⟩
  - (eval c m y * product b)                                                 ∎
  where
  z : Fin (ℕ.suc (ℕ.suc m)) → Carrier
  z zero = y
  z (suc i) = x i
  κ : Fin (ℕ.suc (ℕ.suc m)) → Fin (ℕ.suc (ℕ.suc m)) → Carrier
  κ zero zero = 0#
  κ zero (suc j) = b j
  κ (suc i) zero = a i
  κ (suc i) (suc j) = ι i j
  invκ : Inverses z κ
  invκ zero zero ne = ⊥-elim (ne P.refl)
    where open import Data.Empty using (⊥-elim)
  invκ zero (suc j) _ = hb j
  invκ (suc i) zero _ = ha i
  invκ (suc i) (suc j) ne = inv i j (λ e → ne (P.cong suc e))
  all = residue-low z κ invκ c m NP.≤-refl
