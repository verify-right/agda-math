{-# OPTIONS --safe --without-K #-}
-- Powers of the adjacency matrix of a rotation map count walks.
--
-- For R : V × P → V × P with V = Fin n and P = Fin d, the adjacency matrix
-- is A(u, v) = #{k : R(u, k) lands at v} (`adjacency`). Its t-th power
-- (`adjacency-power`) satisfies
--   Aᵗ(u, w) = #{ks ∈ Pᵗ : the walk from u along ks ends at w}
-- (`power-counts-walks`), Aˢ⁺ᵗ = Aˢ·Aᵗ (`power-+`), rows of Aᵗ sum to dᵗ
-- (`power-row`), and `endpoint` agrees with the walk of
-- `Graph.RotationPower` (`endpoint-walk`). Proof: induction on t, swapping
-- the sums over v and k and collapsing the indicator.
-- Provenance: TauCeti 9843f4fa61c9aac863f258e8f4542716b8e7bc39,
--   TauCeti/Combinatorics/Expanders/RotationMap/Power.lean,
--   `adjCount_rotationPower` (constructive counterpart over ℕ).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
module Graph.RotationWalkCount {n d : ℕ} (R : Fin n × Fin d → Fin n × Fin d) where

open import Data.Nat.Base using (zero; suc; _*_)
open import Data.Nat.Properties using (+-0-commutativeMonoid; +-*-commutativeSemiring; *-comm; *-assoc; *-identityʳ)
open import Data.Nat.Base using (_+_; _^_)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; toList)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring +-*-commutativeSemiring) using (*-distribʳ-sum; *-distribˡ-sum)
open import Combinatorics.IndependentDraws +-*-commutativeSemiring using (delta)
open import Counting.Finite using (does-⇔)
open import Counting.FreeOrbits using ([_])
import Graph.RotationPower as RP

step : Fin n → Fin d → Fin n
step u k = proj₁ (R (u , k))

endpoint : ∀ {t} → Fin n → Vec (Fin d) t → Fin n
endpoint u [] = u
endpoint u (k ∷ ks) = endpoint (step u k) ks

endpoint-walk : ∀ {t} u (ks : Vec (Fin d) t) → endpoint u ks ≡ proj₁ (RP.walk R u (toList ks))
endpoint-walk u [] = refl
endpoint-walk u (k ∷ ks) = endpoint-walk (step u k) ks

-- Σ over Pᵗ.
sum-walks : ∀ t → (Vec (Fin d) t → ℕ) → ℕ
sum-walks zero f = f []
sum-walks (suc t) f = sum (λ k → sum-walks t (λ ks → f (k ∷ ks)))

walks : ∀ t → Fin n → Fin n → ℕ
walks t u w = sum-walks t (λ ks → [ does (endpoint u ks ≟ w) ])

adjacency : Fin n → Fin n → ℕ
adjacency u v = sum (λ k → [ does (step u k ≟ v) ])

adjacency-power : ℕ → Fin n → Fin n → ℕ
adjacency-power zero u w = [ does (u ≟ w) ]
adjacency-power (suc t) u w = sum (λ v → adjacency u v * adjacency-power t v w)

power-counts-walks : ∀ t u w → adjacency-power t u w ≡ walks t u w
power-counts-walks zero u w = refl
power-counts-walks (suc t) u w = begin
  sum (λ v → adjacency u v * adjacency-power t v w)
    ≡⟨ sum-cong-≋ {n} (λ v → *-distribʳ-sum (adjacency-power t v w) (λ k → [ does (step u k ≟ v) ])) ⟩
  sum (λ v → sum (λ k → [ does (step u k ≟ v) ] * adjacency-power t v w))
    ≡⟨ ∑-comm {n} {d} (λ v k → [ does (step u k ≟ v) ] * adjacency-power t v w) ⟩
  sum (λ k → sum (λ v → [ does (step u k ≟ v) ] * adjacency-power t v w))
    ≡⟨ sum-cong-≋ {d} (λ k → collapse (step u k)) ⟩
  sum (λ k → walks t (step u k) w) ∎
  where
  open ≡-Reasoning
  collapse : ∀ x → sum (λ v → [ does (x ≟ v) ] * adjacency-power t v w) ≡ walks t x w
  collapse x = trans (sum-cong-≋ {n} (λ v → cong (λ b → [ b ] * adjacency-power t v w) (does-⇔ sym sym (x ≟ v) (v ≟ x))))
    (trans (delta x (λ v → adjacency-power t v w)) (power-counts-walks t x w))

-- Chapman–Kolmogorov: A^(s+t)(u, w) = Σ_v Aˢ(u, v)·Aᵗ(v, w).
power-+ : ∀ s t u w → adjacency-power (s + t) u w ≡ sum (λ v → adjacency-power s u v * adjacency-power t v w)
power-+ zero t u w = sym (trans (sum-cong-≋ {n} (λ v → cong (λ b → [ b ] * adjacency-power t v w) (does-⇔ sym sym (u ≟ v) (v ≟ u))))
  (delta u (λ v → adjacency-power t v w)))
power-+ (suc s) t u w = begin
  sum (λ x → adjacency u x * adjacency-power (s + t) x w)
    ≡⟨ sum-cong-≋ {n} (λ x → trans (cong (adjacency u x *_) (power-+ s t x w)) (*-distribˡ-sum (adjacency u x) (λ v → adjacency-power s x v * adjacency-power t v w))) ⟩
  sum (λ x → sum (λ v → adjacency u x * (adjacency-power s x v * adjacency-power t v w)))
    ≡⟨ ∑-comm {n} {n} (λ x v → adjacency u x * (adjacency-power s x v * adjacency-power t v w)) ⟩
  sum (λ v → sum (λ x → adjacency u x * (adjacency-power s x v * adjacency-power t v w)))
    ≡⟨ sum-cong-≋ {n} (λ v → trans (sum-cong-≋ {n} (λ x → sym (*-assoc (adjacency u x) _ _)))
         (sym (*-distribʳ-sum (adjacency-power t v w) (λ x → adjacency u x * adjacency-power s x v)))) ⟩
  sum (λ v → adjacency-power (suc s) u v * adjacency-power t v w) ∎
  where open ≡-Reasoning

private
  ones : ∀ m → sum {m} (λ _ → 1) ≡ m
  ones zero = refl
  ones (suc m) = cong suc (ones m)

  -- Σ_v [x = v] = 1.
  indicator-total : ∀ x → sum (λ v → [ does (x ≟ v) ]) ≡ 1
  indicator-total x = trans (sum-cong-≋ {n} (λ v → trans (cong [_] (does-⇔ sym sym (x ≟ v) (v ≟ x))) (sym (*-identityʳ _)))) (delta x (λ _ → 1))

-- Each row of A sums to d, and each row of Aᵗ to dᵗ.
adjacency-row : ∀ u → sum (adjacency u) ≡ d
adjacency-row u = trans (∑-comm {n} {d} (λ v k → [ does (step u k ≟ v) ]))
  (trans (sum-cong-≋ {d} (λ k → indicator-total (step u k))) (ones d))

power-row : ∀ t u → sum (adjacency-power t u) ≡ d ^ t
power-row zero u = indicator-total u
power-row (suc t) u = begin
  sum (λ w → sum (λ v → adjacency u v * adjacency-power t v w))
    ≡⟨ ∑-comm {n} {n} (λ w v → adjacency u v * adjacency-power t v w) ⟩
  sum (λ v → sum (λ w → adjacency u v * adjacency-power t v w))
    ≡⟨ sum-cong-≋ {n} (λ v → trans (sym (*-distribˡ-sum (adjacency u v) (adjacency-power t v))) (cong (adjacency u v *_) (power-row t v))) ⟩
  sum (λ v → adjacency u v * d ^ t)
    ≡⟨ trans (sym (*-distribʳ-sum (d ^ t) (adjacency u))) (cong (_* d ^ t) (adjacency-row u)) ⟩
  d * d ^ t ∎
  where open ≡-Reasoning
