{-# OPTIONS --safe --without-K #-}
-- Divisibility of geometric sums near 1.
--
-- In a commutative ring let Gₙ(α) = Σ_{i<n} αⁱ. Then
--   (α − 1)·Gₙ(α) = αⁿ − 1                         (`telescope`),
--   G_{b·a}(α) = G_a(α)·G_b(αᵃ)                    (`geom-product`),
-- and if d divides α − 1 and the integer ℓ, then d divides G_ℓ(β) for
-- every β = αᵐ, because G_ℓ(β) = Σ_{j<ℓ}(βʲ − 1) + ℓ. Splitting
-- G_{ℓ^(N+1)}(α) = G_{ℓ^N}(α)·G_ℓ(α^(ℓ^N)) gives
--   dᴺ ∣ Σ_{i<ℓᴺ} αⁱ                                (`geom-divisible`).
-- For d = ℓ a prime and α ≡ 1 mod ℓ this is the case r = 1 of the source
-- lemma; d = ℓ = p in ℤ gives pᴺ ∣ (α^(pᴺ) − 1)/(α − 1).
-- Homogenization: for P₀, …, P_N and G = Σₙ F^(N−n)·Pₙ, F − 1 divides
-- G − Σₙ Pₙ (`homogenize-divides`), since F − 1 divides each F^m − 1. In a
-- polynomial ring with F linear and Pₙ the homogeneous components of P,
-- G is homogeneous of degree N and agrees with P where F = 1.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/NumberTheory/CoefficientInclusion.lean,
--   `New.Selmer.pow_dvd_geom_sum` (constructive specialization: valuation
--   r = 1, any commutative ring, divisibility instead of the ℓ-adic
--   valuation on ℤ̄_ℓ). The telescoping identity is Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/Algebra/Ring/GeomSum.lean, `geom_sum_mul`. Homogenization:
--   grh/src/Lib/General/Algebra/MultivariatePolynomials.lean,
--   `New.exists_isHomogeneous_sub_one_dvd_sub` (ring-element core of the
--   divisibility; homogeneity itself is not formalized).
open import Algebra.Bundles using (CommutativeRing)
module NumberTheory.GeometricSum {c ℓ′} (R : CommutativeRing c ℓ′) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)

open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*; ^-assocʳ)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)
open import Algebra.Definitions.RawMagma *-rawMagma using (_∣_; _∣ʳ_; _,_)
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-+; sum-scaleˡ; sum-last; sum-split; sum-const)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

-- Gₙ(α) = Σ_{i<n} αⁱ.
geom : Carrier → ℕ → Carrier
geom α n = sum n (λ i → α ^ i)

telescope : ∀ α n → (α - 1#) * geom α n ≈ α ^ n - 1#
telescope α zero = trans (zeroʳ _) (sym (-‿inverseʳ 1#))
telescope α (suc n) = begin
  (α - 1#) * geom α (suc n)            ≈⟨ *-congˡ (sum-last n (λ i → α ^ i)) ⟩
  (α - 1#) * (geom α n + α ^ n)        ≈⟨ distribˡ (α - 1#) _ _ ⟩
  (α - 1#) * geom α n + (α - 1#) * α ^ n ≈⟨ +-congʳ (telescope α n) ⟩
  α ^ n - 1# + (α - 1#) * α ^ n         ≈⟨ solve 2 (λ a p → p :- con (+ 1) :+ (a :- con (+ 1)) :* p := a :* p :- con (+ 1)) refl α (α ^ n) ⟩
  α * α ^ n - 1#                        ∎

geom-suc : ∀ β b → geom β (suc b) ≈ 1# + β * geom β b
geom-suc β b = +-congˡ (sum-scaleˡ b β (λ j → β ^ j))

geom-product : ∀ α a b → geom α (b ℕ.* a) ≈ geom α a * geom (α ^ a) b
geom-product α a zero = sym (zeroʳ _)
geom-product α a (suc b) = begin
  geom α (a ℕ.+ b ℕ.* a)                              ≈⟨ sum-split a (b ℕ.* a) (λ i → α ^ i) ⟩
  geom α a + sum (b ℕ.* a) (λ j → α ^ (a ℕ.+ j))       ≈⟨ +-congˡ (trans (sum-cong (b ℕ.* a) (λ j → ^-homo-* α a j)) (sum-scaleˡ (b ℕ.* a) (α ^ a) (λ j → α ^ j))) ⟩
  geom α a + α ^ a * geom α (b ℕ.* a)                  ≈⟨ +-congˡ (*-congˡ (geom-product α a b)) ⟩
  geom α a + α ^ a * (geom α a * geom (α ^ a) b)        ≈⟨ solve 3 (λ g A h → g :+ A :* (g :* h) := g :* (con (+ 1) :+ A :* h)) refl (geom α a) (α ^ a) (geom (α ^ a) b) ⟩
  geom α a * (1# + α ^ a * geom (α ^ a) b)             ≈⟨ *-congˡ (sym (geom-suc (α ^ a) b)) ⟩
  geom α a * geom (α ^ a) (suc b)                     ∎

------------------------------------------------------------------------
-- Divisibility

private
  ∣-trans : ∀ {x y z} → x ∣ y → y ∣ z → x ∣ z
  ∣-trans (p , e) (q , e′) = q * p , trans (*-assoc q p _) (trans (*-congˡ e) e′)

  ∣-+ : ∀ {d x y} → d ∣ x → d ∣ y → d ∣ x + y
  ∣-+ (p , e) (q , e′) = p + q , trans (distribʳ _ p q) (+-cong e e′)

  ∣-* : ∀ {a b x y} → a ∣ x → b ∣ y → a * b ∣ x * y
  ∣-* {a} {b} (p , e) (q , e′) = p * q , trans (solve 4 (λ p q a b → p :* q :* (a :* b) := p :* a :* (q :* b)) refl p q a b) (*-cong e e′)

  ∣-sum : ∀ {d} n f → (∀ j → d ∣ f j) → d ∣ sum n f
  ∣-sum {d} zero f h = 0# , zeroˡ d
  ∣-sum (suc n) f h = ∣-+ (h 0) (∣-sum n (λ j → f (suc j)) (λ j → h (suc j)))

  ∣-cong : ∀ {d x y} → d ∣ x → x ≈ y → d ∣ y
  ∣-cong (p , e) x≈y = p , trans e x≈y

  ∣-congˡ : ∀ {d d′ x} → d ≈ d′ → d ∣ x → d′ ∣ x
  ∣-congˡ d≈d′ (p , e) = p , trans (*-congˡ (sym d≈d′)) e

-- α − 1 divides αⁿ − 1.
sub-one-divides : ∀ α n → α - 1# ∣ α ^ n - 1#
sub-one-divides α n = geom α n , trans (*-comm _ _) (telescope α n)

-- d ∣ β − 1 and d ∣ ℓ give d ∣ G_ℓ(β).
factor-divisible : ∀ {d} β ℓ → d ∣ β - 1# → d ∣ ℓ × 1# → d ∣ geom β ℓ
factor-divisible β ℓ hβ hℓ = ∣-cong (∣-+ (∣-sum ℓ (λ j → β ^ j - 1#) (λ j → ∣-trans hβ (sub-one-divides β j))) hℓ)
  (trans (+-congˡ (sym (sum-const ℓ 1#))) (trans (sym (sum-+ ℓ _ _)) (sum-cong ℓ (λ j → solve 1 (λ p → p :- con (+ 1) :+ con (+ 1) := p) refl (β ^ j)))))

-- dᴺ ∣ Σ_{i<ℓᴺ} αⁱ.
geom-divisible : ∀ {d} α ℓ N → d ∣ α - 1# → d ∣ ℓ × 1# → d ^ N ∣ geom α (ℓ ℕ.^ N)
geom-divisible {d} α ℓ zero hα hℓ = geom α 1 , trans (*-identityʳ _) refl
geom-divisible {d} α ℓ (suc N) hα hℓ = ∣-congˡ (*-comm (d ^ N) d)
  (∣-cong (∣-* (geom-divisible α ℓ N hα hℓ) (factor-divisible (α ^ (ℓ ℕ.^ N)) ℓ (∣-trans hα (sub-one-divides α (ℓ ℕ.^ N))) hℓ))
    (sym (geom-product α (ℓ ℕ.^ N) ℓ)))

------------------------------------------------------------------------
-- Homogenization by an element F

-- G = Σ_{n≤N} F^(N−n)·Pₙ for components P₀, …, P_N.
homogenize : Carrier → ℕ → (ℕ → Carrier) → Carrier
homogenize F N P = sum (suc N) (λ n → F ^ (N ℕ.∸ n) * P n)

private
  sum-neg : ∀ n f → sum n (λ j → - f j) ≈ - sum n f
  sum-neg zero f = sym (trans (sym (+-identityʳ (- 0#))) (-‿inverseˡ 0#))
  sum-neg (suc n) f = trans (+-congˡ (sum-neg n (λ j → f (suc j)))) (solve 2 (λ a b → (:- a) :+ (:- b) := :- (a :+ b)) refl _ _)

-- F − 1 divides G − Σₙ Pₙ: G and Σ Pₙ agree wherever F = 1.
homogenize-divides : ∀ F N P → F - 1# ∣ homogenize F N P - sum (suc N) P
homogenize-divides F N P = ∣-cong (∣-sum (suc N) (λ n → (F ^ (N ℕ.∸ n) - 1#) * P n) (λ n → ∣-trans (sub-one-divides F (N ℕ.∸ n)) (P n , *-comm (P n) _)))
  (trans (sum-cong (suc N) (λ n → solve 2 (λ a p → (a :- con (+ 1)) :* p := a :* p :+ (:- p)) refl (F ^ (N ℕ.∸ n)) (P n)))
    (trans (sum-+ (suc N) (λ n → F ^ (N ℕ.∸ n) * P n) (λ n → - P n)) (+-congˡ (sum-neg (suc N) P))))
