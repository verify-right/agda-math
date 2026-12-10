{-# OPTIONS --safe --without-K #-}
-- Cyclic-shift enumerators for composite lengths.
--
-- Label the positions ℤ/n by x : Vec (Fin q) n and weight a labelling by
-- the edges i → i + h of the translation by h:
--   weight x = ∏_{i ∈ ℤ/n} T(xᵢ, x_{i+h}).
-- With d = gcd(n, h) and m = n/d, translation by h splits ℤ/n into d
-- cycles of length m, (a, j) ↦ a + j·h (`NumberTheory.CyclicOrbits`).
-- Along a cycle the successor of j is j + 1 mod m (`shift-orbit`), so the
-- weight is a product of d cycle weights cyc(z) = ∏_{j<m} T(z_j, z_{j+1})
-- (`weight-orbits`), and
--   Σ_x weight x = (Σ_{z ∈ (Fin q)^m} cyc z)^d                (`enumerator`).
-- For q = 2 and T(a, b) = U^b·V^(a∧b), the left side is Σ_x U^|x| V^T(x)
-- with T(x) = #{i : xᵢ = x_{i+h} = 1}, and Σ_z cyc z = tr(T^m) is the
-- cycle enumerator tr [[1, U], [1, UV]]^m (`Matrix.CycleWeight.cycle-trace`):
--   Σ_x weight x = tr(T^m)^d                                    (`enumerator-trace`).
-- Source: ePrint 2025/2180, Section 4, Theorems 2–5 (composite-length
--   overlap enumerator); finite permutation generalization.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Fin.Base using (Fin)
module Matrix.CompositeCycle {c ℓ} (R : CommutativeSemiring c ℓ) (q : ℕ)
  (T : Fin q → Fin q → CommutativeSemiring.Carrier R)
  (n h : ℕ) .{{n≢0 : NonZero n}} where

open CommutativeSemiring R renaming (_+_ to _⊕_)
open import Data.Nat.Base as ℕ using (zero; suc; _+_; _<_; _%_)
open import Data.Nat.DivMod using (m%n<n; %-distribˡ-+; m%n%n≡m%n; [m+kn]%n≡m%n; m<n⇒m%n≡m; n%n≡0)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as F using (toℕ; fromℕ<; combine; remQuot)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ-injective; toℕ<n; remQuot-combine; combine-remQuot; *↔×)
open import Data.Fin.Permutation using (Permutation; permutation)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.Reasoning.Setoid setoid
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import NumberTheory.CyclicOrbits n h using (d; m; m-nonzero; point; orbits; orbits-value; n-split; h′; h-split)
open import Counting.Finite using (Finite; vectors)
open import Counting.WeightedFinite +-commutativeMonoid using (Σ[_]; Σ-cong; bijection; vectorsᴱ; cons-sum)
import Algebra.Properties.CommutativeMonoid.Sum *-commutativeMonoid as Prod
open Prod using () renaming (sum to ∏; sum-cong-≋ to ∏-cong)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Counting.WeightedFinite *-commutativeMonoid using () renaming (sum-combine to ∏-combine)
open import Matrix.CycleWeight R q T using (next; cycle-weight; cycle-trace)
import Data.List.Base as List
import Matrix.Transfer R (List.allFin q) as Tr

------------------------------------------------------------------------
-- Successors.

-- i + h on ℤ/n.
shiftₙ : Fin n → Fin n
shiftₙ i = fromℕ< (m%n<n (toℕ i + h) n)

σ : Fin d × Fin m → Fin n
σ = Inverse.to orbits

private
  mod-shift : ∀ x → (x % n + h) % n ≡ (x + h) % n
  mod-shift x = P.trans (%-distribˡ-+ (x % n) h n)
    (P.trans (P.cong (λ u → (u + h % n) % n) (m%n%n≡m%n x n)) (P.sym (%-distribˡ-+ x h n)))

  -- n ∣ m·h, so a full cycle returns: point a m = point a 0.
  wrap : ∀ a → point a m ≡ point a 0
  wrap a = P.trans (P.cong (λ u → (a + u) % n) mh) (P.trans ([m+kn]%n≡m%n a h′ n)
    (P.cong (_% n) (P.sym (ℕP.+-identityʳ a))))
    where
    mh : m ℕ.* h ≡ h′ ℕ.* n
    mh = P.trans (P.cong (m ℕ.*_) h-split) (P.trans (arith m h′ d) (P.cong (h′ ℕ.*_) (P.sym n-split)))
      where
      arith : ∀ m h′ d → m ℕ.* (h′ ℕ.* d) ≡ h′ ℕ.* (m ℕ.* d)
      arith = solve-∀

-- Translation by h moves along a cycle: σ(a, j) + h = σ(a, j + 1 mod m).
shift-orbit : ∀ a j → shiftₙ (σ (a , j)) ≡ σ (a , next j)
shift-orbit a j = toℕ-injective (P.trans (toℕ-fromℕ< _) (P.trans (P.cong (λ u → (u + h) % n) (orbits-value a j))
  (P.trans (mod-shift (toℕ a + toℕ j ℕ.* h)) (P.trans step (P.sym (orbits-value a (next j)))))))
  where
  step : (toℕ a + toℕ j ℕ.* h + h) % n ≡ point (toℕ a) (toℕ (next j))
  step with ℕP.<-cmp (suc (toℕ j)) m
  ... | tri< lt _ _ = P.trans (P.cong (_% n) (arith (toℕ a) (toℕ j) h))
    (P.cong (point (toℕ a)) (P.sym (P.trans (toℕ-fromℕ< _) (m<n⇒m%n≡m lt))))
    where
    arith : ∀ a j h → a + j ℕ.* h + h ≡ a + suc j ℕ.* h
    arith = solve-∀
  ... | tri≈ _ eq _ = P.trans (P.cong (_% n) (arith (toℕ a) (toℕ j) h))
    (P.trans (P.cong (point (toℕ a)) eq) (P.trans (wrap (toℕ a))
    (P.cong (point (toℕ a)) (P.sym (P.trans (toℕ-fromℕ< _) (P.trans (P.cong (_% m) eq) (n%n≡0 m)))))))
    where
    arith : ∀ a j h → a + j ℕ.* h + h ≡ a + suc j ℕ.* h
    arith = solve-∀
  ... | tri> _ _ gt = Data.Empty.⊥-elim (ℕP.<-irrefl P.refl (ℕP.<-≤-trans gt (toℕ<n j)))
    where import Data.Empty

------------------------------------------------------------------------
-- Weights.

weight : Vec (Fin q) n → Carrier
weight x = ∏ {n} (λ i → T (lookup x i) (lookup x (shiftₙ i)))

cyc : Vec (Fin q) m → Carrier
cyc = cycle-weight m

-- Labellings of ℤ/n are labellings of the d cycles.
relabel : Vec (Vec (Fin q) m) d ↔ Vec (Fin q) n
relabel = mk↔ₛ′ to from to-from from-to
  where
  to : Vec (Vec (Fin q) m) d → Vec (Fin q) n
  to y = tabulate (λ i → let p = Inverse.from orbits i in lookup (lookup y (proj₁ p)) (proj₂ p))
  from : Vec (Fin q) n → Vec (Vec (Fin q) m) d
  from x = tabulate (λ a → tabulate (λ j → lookup x (σ (a , j))))
  to-from : ∀ x → to (from x) ≡ x
  to-from x = P.trans (tabulate-cong λ i → P.trans
      (P.cong (λ v → lookup v (proj₂ (Inverse.from orbits i))) (lookup∘tabulate _ (proj₁ (Inverse.from orbits i))))
      (P.trans (lookup∘tabulate _ (proj₂ (Inverse.from orbits i))) (P.cong (lookup x) (Inverse.strictlyInverseˡ orbits i))))
    (tabulate∘lookup x)
  from-to : ∀ y → from (to y) ≡ y
  from-to y = P.trans (tabulate-cong λ a → P.trans (tabulate-cong λ j → P.trans (lookup∘tabulate _ (σ (a , j)))
      (P.cong (λ p → lookup (lookup y (proj₁ p)) (proj₂ p)) (Inverse.strictlyInverseʳ orbits (a , j))))
      (tabulate∘lookup (lookup y a)))
    (tabulate∘lookup y)

-- Reindex the product over ℤ/n by the cycles.
weight-orbits : ∀ y → weight (Inverse.to relabel y) ≈ ∏ {d} (λ a → cyc (lookup y a))
weight-orbits y = begin
  ∏ {n} g                                     ≈⟨ Prod.sum-permute g π ⟩
  ∏ {d ℕ.* m} (λ k → g (σ (remQuot m k)))     ≈⟨ ∏-combine d m (λ k → g (σ (remQuot m k))) ⟩
  ∏ {d} (λ a → ∏ {m} (λ j → g (σ (remQuot m (combine a j)))))
                                              ≈⟨ ∏-cong {d} (λ a → ∏-cong {m} (λ j → reflexive (P.cong (λ p → g (σ p)) (remQuot-combine a j)))) ⟩
  ∏ {d} (λ a → ∏ {m} (λ j → g (σ (a , j))))   ≈⟨ ∏-cong {d} (λ a → ∏-cong {m} (λ j → reflexive (edge a j))) ⟩
  ∏ {d} (λ a → cyc (lookup y a))              ∎
  where
  x = Inverse.to relabel y
  g : Fin n → Carrier
  g i = T (lookup x i) (lookup x (shiftₙ i))
  π : Permutation (d ℕ.* m) n
  π = ↔-trans (*↔× {d} {m}) orbits
  label : ∀ a j → lookup x (σ (a , j)) ≡ lookup (lookup y a) j
  label a j = P.trans (lookup∘tabulate _ (σ (a , j)))
    (P.cong (λ p → lookup (lookup y (proj₁ p)) (proj₂ p)) (Inverse.strictlyInverseʳ orbits (a , j)))
  edge : ∀ a j → g (σ (a , j)) ≡ T (lookup (lookup y a) j) (lookup (lookup y a) (next j))
  edge a j = P.cong₂ T (label a j) (P.trans (P.cong (lookup x) (shift-orbit a j)) (label a (next j)))

------------------------------------------------------------------------
-- The enumerator.

-- Σ_{y ∈ Zᵏ} ∏_a f(y_a) = (Σ_z f z)^k.
power-sum : ∀ {Z} (E : Finite Z) (f : Z → Carrier) k →
  Σ[ vectorsᴱ E k ] (λ y → ∏ {k} (λ a → f (lookup y a))) ≈ (Σ[ E ] f) ^ k
power-sum E f zero = +-identityʳ 1#
power-sum E f (suc k) = begin
  Σ[ vectorsᴱ E (suc k) ] (λ y → ∏ {suc k} (λ a → f (lookup y a)))
    ≈⟨ cons-sum E k (λ y → ∏ {suc k} (λ a → f (lookup y a))) ⟩
  Σ[ E ] (λ z → Σ[ vectorsᴱ E k ] (λ w → f z * ∏ {k} (λ a → f (lookup w a))))
    ≈⟨ Σ-cong E (λ z → sym (*-distribˡ-sum {Finite.size (vectorsᴱ E k)} (f z) (λ i → ∏ {k} (λ a → f (lookup (Finite.to (vectorsᴱ E k) i) a))))) ⟩
  Σ[ E ] (λ z → f z * Σ[ vectorsᴱ E k ] (λ w → ∏ {k} (λ a → f (lookup w a))))
    ≈⟨ sym (*-distribʳ-sum {Finite.size E} (Σ[ vectorsᴱ E k ] (λ w → ∏ {k} (λ a → f (lookup w a)))) (λ i → f (Finite.to E i))) ⟩
  Σ[ E ] f * Σ[ vectorsᴱ E k ] (λ w → ∏ {k} (λ a → f (lookup w a)))
    ≈⟨ *-congˡ (power-sum E f k) ⟩
  Σ[ E ] f * (Σ[ E ] f) ^ k ∎

enumerator : Σ[ vectors q n ] weight ≈ (Σ[ vectors q m ] cyc) ^ d
enumerator = begin
  Σ[ vectors q n ] weight
    ≈⟨ bijection (vectorsᴱ (vectors q m) d) (vectors q n) relabel weight ⟩
  Σ[ vectorsᴱ (vectors q m) d ] (λ y → weight (Inverse.to relabel y))
    ≈⟨ Σ-cong (vectorsᴱ (vectors q m) d) weight-orbits ⟩
  Σ[ vectorsᴱ (vectors q m) d ] (λ y → ∏ {d} (λ a → cyc (lookup y a)))
    ≈⟨ power-sum (vectors q m) cyc d ⟩
  (Σ[ vectors q m ] cyc) ^ d ∎

-- With m = k + 1: Σ_x weight x = (tr T^(k+1))^d.
enumerator-trace : ∀ k → m ≡ suc k → Σ[ vectors q n ] weight ≈ (Tr.Σ (λ a → Tr.power T k a a)) ^ d
enumerator-trace k m≡ = trans enumerator (^-congˡ d (cycles m≡))
  where
  open import Algebra.Properties.Semiring.Exp semiring using (^-congˡ)
  cycles : ∀ {M} .{{_ : NonZero M}} → M ≡ suc k → Σ[ vectors q M ] (cycle-weight M) ≈ Tr.Σ (λ a → Tr.power T k a a)
  cycles P.refl = cycle-trace k
