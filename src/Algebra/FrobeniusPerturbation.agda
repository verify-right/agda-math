{-# OPTIONS --safe --without-K #-}
-- Perturbing c·tr A − ‖A‖² by a small error.
--
-- For vectors (e.g. flattened matrices) G = A + E with a linear functional
-- tr (tr x = Σᵢ wᵢxᵢ, e.g. the trace) and the squared norm ‖x‖² = Σᵢ xᵢ²:
-- if c, B, M ≥ 0, tr E ≤ B, ‖E‖² ≤ B² and ‖G‖² ≤ M², then
--   c·tr G − ‖G‖² − B(c + 2M + B) ≤ c·tr A − ‖A‖²       (`perturb`).
-- Proof: ‖A‖² = ‖G‖² − 2⟨G, E⟩ + ‖E‖², and ⟨G, E⟩ ≥ −MB because
-- ⟨G, E⟩² ≤ ‖G‖²‖E‖² ≤ (MB)² (Cauchy–Schwarz) and squares of nonnegative
-- elements reflect ≤ (`reflect`, e.g. `Algebra.RationalSquareReflect`).
-- M replaces √‖G‖²; no square roots are taken.
-- Provenance: anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/Assembly/SeamMult.lean, `ctr_sub_frobSq_perturb`
--   (constructive counterpart: a bound M ≥ √‖G‖² as input, only tr E ≤ B used).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
open import Data.Sum.Base using (_⊎_)
module Algebra.FrobeniusPerturbation {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x))
  (total : ∀ x y → Ordered._≤_ O x y ⊎ Ordered._≤_ O y x)
  (reflect : let open CommutativeRing R; open Ordered O in ∀ {x y} → 0# ≤ x → 0# ≤ y → x * x ≤ y * y → x ≤ y) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Sum.Base using (inj₁; inj₂)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Algebra.OrderedSums R O square-nonneg using (cauchy-schwarz)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
open import Data.Integer.Base using (+_)

module _ {n} (w : Fin n → Carrier) (A E : Fin n → Carrier) where
  G : Fin n → Carrier
  G i = A i + E i

  tr : (Fin n → Carrier) → Carrier
  tr x = sum (λ i → w i * x i)

  ‖_‖² : (Fin n → Carrier) → Carrier
  ‖ x ‖² = sum (λ i → x i * x i)

  ⟨G,E⟩ : Carrier
  ⟨G,E⟩ = sum (λ i → G i * E i)

  private
    Σ-cong : ∀ {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
    Σ-cong {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

    Σ-+ : (f g : Fin n → Carrier) → sum (λ i → f i + g i) ≈ sum f + sum g
    Σ-+ f g = CM.∑-distrib-+ f g

    mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
    mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

    neg-anti : ∀ {x y} → x ≤ y → - y ≤ - x
    neg-anti {x} {y} h = ≤-trans (≤-reflexive (solve 2 (λ x y → :- y := x :+ (:- x :+ :- y)) refl x y))
      (≤-trans (+-mono h ≤-refl) (≤-reflexive (solve 2 (λ x y → y :+ (:- x :+ :- y) := :- x) refl x y)))

    -- ‖A‖² = ‖G‖² − (⟨G,E⟩ + ⟨G,E⟩) + ‖E‖², since A = G − E.
    expand : ‖ A ‖² ≈ ‖ G ‖² - (⟨G,E⟩ + ⟨G,E⟩) + ‖ E ‖²
    expand = trans (Σ-cong (λ i → solve 2 (λ a e → a :* a := (a :+ e) :* (a :+ e) :+ :- ((a :+ e) :* e :+ (a :+ e) :* e) :+ e :* e) refl (A i) (E i)))
      (trans (Σ-+ (λ i → G i * G i + - (G i * E i + G i * E i)) (λ i → E i * E i))
        (+-congʳ (trans (Σ-+ (λ i → G i * G i) (λ i → - (G i * E i + G i * E i)))
          (+-congˡ (trans (sum-neg (λ i → G i * E i + G i * E i)) (-‿cong (Σ-+ (λ i → G i * E i) (λ i → G i * E i))))))))
      where open import Matrix.Ring ring using (sum-neg)

    linear : tr A ≈ tr G - tr E
    linear = trans (Σ-cong (λ i → solve 3 (λ w a e → w :* a := w :* (a :+ e) :+ :- (w :* e)) refl (w i) (A i) (E i)))
      (trans (Σ-+ (λ i → w i * G i) (λ i → - (w i * E i))) (+-congˡ (sum-neg (λ i → w i * E i))))
      where open import Matrix.Ring ring using (sum-neg)

  perturb : ∀ c B M → 0# ≤ c → 0# ≤ B → 0# ≤ M → tr E ≤ B → ‖ E ‖² ≤ B * B → ‖ G ‖² ≤ M * M →
    c * tr G - ‖ G ‖² - B * (c + (M + M) + B) ≤ c * tr A - ‖ A ‖²
  perturb c B M c≥0 B≥0 M≥0 trE ‖E‖ ‖G‖ = ≤-trans (≤-reflexive left)
    (≤-trans (+-mono (+-mono (+-mono (≤-refl {c * tr G - ‖ G ‖²}) (neg-anti (*-mono-nonneg c≥0 trE))) cross) (neg-anti ‖E‖))
      (≤-reflexive right))
    where
    g = ⟨G,E⟩
    MB = M * B
    MB≥0 : 0# ≤ MB
    MB≥0 = mul-nonneg M≥0 B≥0
    -- −MB ≤ ⟨G,E⟩.
    lower : - MB ≤ g
    lower with total 0# g
    ... | inj₁ g≥0 = ≤-trans (neg-anti MB≥0) (≤-trans (≤-reflexive (solve 0 (:- con (+ 0) := con (+ 0)) refl)) g≥0)
    ... | inj₂ g≤0 = ≤-trans (neg-anti (reflect (≤-trans (≤-reflexive (solve 0 (con (+ 0) := :- con (+ 0)) refl)) (neg-anti g≤0)) MB≥0 squares))
      (≤-reflexive (solve 1 (λ g → :- (:- g) := g) refl g))
      where
      squares : - g * - g ≤ MB * MB
      squares = ≤-trans (≤-reflexive (solve 1 (λ g → :- g :* :- g := g :* g) refl g))
        (≤-trans (cauchy-schwarz G E)
          (≤-trans (*-mono′ ‖G‖ ‖E‖ (≤-trans (≤-reflexive (sym (CM.sum-replicate-zero n))) (sum-mono (λ i → square-nonneg (E i)))) (mul-nonneg M≥0 M≥0))
            (≤-reflexive (solve 2 (λ m b → m :* m :* (b :* b) := m :* b :* (m :* b)) refl M B))))
        where
        *-mono′ : ∀ {a a′ b b′} → a ≤ a′ → b ≤ b′ → 0# ≤ b → 0# ≤ a′ → a * b ≤ a′ * b′
        *-mono′ {a} {a′} {b} {b′} ha hb b≥0 a′≥0 = ≤-trans (≤-reflexive (*-comm a b)) (≤-trans (*-mono-nonneg b≥0 ha) (≤-trans (≤-reflexive (*-comm b a′)) (*-mono-nonneg a′≥0 hb)))
    cross : - (MB + MB) ≤ g + g
    cross = ≤-trans (≤-reflexive (solve 1 (λ x → :- (x :+ x) := :- x :+ :- x) refl MB)) (+-mono lower lower)
    left : c * tr G - ‖ G ‖² - B * (c + (M + M) + B) ≈ c * tr G - ‖ G ‖² + - (c * B) + - (MB + MB) + - (B * B)
    left = solve 5 (λ c t s b m → c :* t :- s :- b :* (c :+ (m :+ m) :+ b) := c :* t :- s :+ :- (c :* b) :+ :- (m :* b :+ m :* b) :+ :- (b :* b)) refl c (tr G) ‖ G ‖² B M
    right : c * tr G - ‖ G ‖² + - (c * tr E) + (g + g) + - ‖ E ‖² ≈ c * tr A - ‖ A ‖²
    right = sym (trans (+-cong (*-congˡ linear) (-‿cong expand))
      (solve 6 (λ c t u s g e → c :* (t :- u) :+ :- (s :- (g :+ g) :+ e) := c :* t :- s :+ :- (c :* u) :+ (g :+ g) :+ :- e) refl c (tr G) (tr E) ‖ G ‖² g ‖ E ‖²))
