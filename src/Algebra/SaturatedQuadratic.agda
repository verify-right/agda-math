{-# OPTIONS --safe --without-K #-}
-- Jensen's inequality for the saturated quadratic, via affine minorants.
--
-- For c ≥ 0 let g_c(x) = x² − cx for x ≤ c and g_c(x) = cx − c² for
-- c ≤ x (both agree at x = c; this is x² − cx − max(x − c, 0)²). The lines
-- L_t(x) = (2t − c)x − t² with 0 ≤ t ≤ c lie below g_c on x ≥ 0
-- (`affine-le`), and L_t touches g_c at t = min(x, c) (`affine-eq`). An
-- average of lines is the line at the average, so for weights w ≥ 0 with
-- Σw = 1 and points μ ≥ 0,
--   g_c(Σ wᵢμᵢ) ≤ Σ wᵢ g_c(μᵢ)                       (`jensen`).
-- Also, if at most b of the qᵢ are nonzero, then
--   2cΣqᵢ − b·c² ≤ Σqᵢ²                              (`support-bound`),
-- since 2cq − c² ≤ q² termwise and the term is 0 when q = 0. For n ≥ 0,
--   c·p + g_c(p) − 2c·n ≤ (p − n)²                    (`sq-sub-ge-g`),
-- and summed over i (`sum-sq-sub-ge-g`). For k ≥ 0, m ≥ 0 and at most r
-- nonzero pᵢ,
--   2kΣpᵢ − r·k² − 4kΣmᵢ ≤ Σ(pᵢ − mᵢ)²               (`sum-sq-diff-lower`),
-- from (p − m)² ≥ 2k(p − m) − k² and 2km ≥ 0. The function
-- k_c(p) = c·p − g_c(p) is monotone in p (`kc-mono`).
-- The order is `Probability.Order.Ordered` with nonnegative squares and a
-- totality witness (computational for ℚ).
-- Provenance:
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/ZeroSide/RankTraceMult.lean, `gc`, `gc_of_le`,
--   `gc_of_ge`, `affine_le_gc`, `affine_eq_gc`, `gc_sum_le`, `sq_sub_ge_gc`,
--   `sum_sq_sub_ge_gc`, `kc_eq` (as the definition of `kc`), `kc_mono`
--   (direct port to ordered commutative rings, g_c defined by cases;
--   `sq_sub_ge_gc` needs only n ≥ 0, and `kc_mono` needs no c ≥ 0);
--   zeta23/Zeta23/LinAlg/RankTrace.lean, `sum_sq_lower_of_card_pos_le`
--   (direct port; the support count is the number of i with qᵢ ≉ 0),
--   `sum_sq_diff_lower` (specialization c = 2k, which avoids dividing by 4).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Probability.Order using (Ordered)
module Algebra.SaturatedQuadratic {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x))
  (total : ∀ x y → Ordered._≤_ O x y ⊎ Ordered._≤_ O y x) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ) renaming (zero to 0ℕ; suc to 1+)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CSum
open import Matrix.Ring ring using (sum-neg)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)
open import Relation.Binary.Reasoning.Setoid setoid

private
  from-difference : ∀ {x y} → 0# ≤ y - x → x ≤ y
  from-difference {x} {y} h = ≤-trans (≤-reflexive (sym (+-identityˡ x)))
    (≤-trans (+-mono h ≤-refl) (≤-reflexive (solve 2 (λ x y → (y :- x) :+ x := y) refl x y)))

  to-difference : ∀ {x y} → x ≤ y → 0# ≤ y - x
  to-difference {x} {y} h = ≤-trans (≤-reflexive (sym (-‿inverseʳ x))) (+-mono h ≤-refl)

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  add-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x + y
  add-nonneg hx hy = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono hx hy)

module _ (k : Carrier) where
  -- k plays the role of c.

  g : Carrier → Carrier
  g x with total x k
  ... | inj₁ _ = x * x - k * x
  ... | inj₂ _ = k * x - k * k

  line : Carrier → Carrier → Carrier
  line t x = ((t + t) - k) * x - t * t

  -- The touching point min(x, k).
  touch : Carrier → Carrier
  touch x with total x k
  ... | inj₁ _ = x
  ... | inj₂ _ = k

  affine-le : ∀ {t x} → 0# ≤ t → t ≤ k → 0# ≤ x → line t x ≤ g x
  affine-le {t} {x} t≥0 t≤k x≥0 with total x k
  ... | inj₁ _ = from-difference (≤-trans (square-nonneg (x - t)) (≤-reflexive
        (solve 3 (λ t x k → (x :- t) :* (x :- t) := (x :* x :- k :* x) :- (((t :+ t) :- k) :* x :- t :* t)) refl t x k)))
  ... | inj₂ k≤x = from-difference (≤-trans
        (add-nonneg (square-nonneg (k - t)) (mul-nonneg (add-nonneg (to-difference t≤k) (to-difference t≤k)) (to-difference k≤x)))
        (≤-reflexive (solve 3 (λ t x k → (k :- t) :* (k :- t) :+ ((k :- t) :+ (k :- t)) :* (x :- k)
                                       := (k :* x :- k :* k) :- (((t :+ t) :- k) :* x :- t :* t)) refl t x k)))

  affine-eq : ∀ x → line (touch x) x ≈ g x
  affine-eq x with total x k
  ... | inj₁ _ = solve 2 (λ x k → ((x :+ x) :- k) :* x :- x :* x := x :* x :- k :* x) refl x k
  ... | inj₂ _ = solve 2 (λ x k → ((k :+ k) :- k) :* x :- k :* k := k :* x :- k :* k) refl x k

  touch-nonneg : 0# ≤ k → ∀ {x} → 0# ≤ x → 0# ≤ touch x
  touch-nonneg k≥0 {x} x≥0 with total x k
  ... | inj₁ _ = x≥0
  ... | inj₂ _ = k≥0

  touch-le : ∀ x → touch x ≤ k
  touch-le x with total x k
  ... | inj₁ x≤k = x≤k
  ... | inj₂ _ = ≤-refl

  private
    sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
    sum-nonneg {0ℕ} h = ≤-refl
    sum-nonneg {1+ n} h = add-nonneg (h zero) (sum-nonneg (λ i → h (suc i)))

    -- The weighted average of a line is the line at the average.
    line-average : ∀ {n} t (w μ : Fin n → Carrier) → sum w ≈ 1# →
      sum (λ i → w i * line t (μ i)) ≈ line t (sum (λ i → w i * μ i))
    line-average t w μ total-w = begin
      sum (λ i → w i * line t (μ i))
        ≈⟨ sum-cong-≋ (λ i → solve 4 (λ w a m s → w :* (a :* m :- s) := a :* (w :* m) :- s :* w) refl (w i) ((t + t) - k) (μ i) (t * t)) ⟩
      sum (λ i → a * (w i * μ i) - s * w i)
        ≈⟨ trans (CSum.∑-distrib-+ (λ i → a * (w i * μ i)) (λ i → - (s * w i))) (+-congˡ (sum-neg (λ i → s * w i))) ⟩
      sum (λ i → a * (w i * μ i)) - sum (λ i → s * w i)
        ≈⟨ +-cong (sym (*-distribˡ-sum a (λ i → w i * μ i))) (-‿cong (sym (*-distribˡ-sum s w))) ⟩
      a * sum (λ i → w i * μ i) - s * sum w
        ≈⟨ +-congˡ (-‿cong (trans (*-congˡ total-w) (*-identityʳ s))) ⟩
      line t (sum (λ i → w i * μ i)) ∎
      where
      a = (t + t) - k
      s = t * t

  jensen : 0# ≤ k → ∀ {n} (w μ : Fin n → Carrier) → (∀ i → 0# ≤ w i) → sum w ≈ 1# → (∀ i → 0# ≤ μ i) →
    g (sum (λ i → w i * μ i)) ≤ sum (λ i → w i * g (μ i))
  jensen k≥0 w μ w≥0 total-w μ≥0 =
    ≤-trans (≤-reflexive (sym (affine-eq x̄)))
    (≤-trans (≤-reflexive (sym (line-average t w μ total-w)))
      (sum-mono (λ i → *-mono-nonneg (w≥0 i) (affine-le (touch-nonneg k≥0 x̄≥0) (touch-le x̄) (μ≥0 i)))))
    where
    x̄ = sum (λ i → w i * μ i)
    x̄≥0 = sum-nonneg (λ i → mul-nonneg (w≥0 i) (μ≥0 i))
    t = touch x̄

  -- (p − n)² ≥ k·p + g(p) − 2k·n for p, n ≥ 0.
  sq-sub-ge-g : ∀ {p n} → 0# ≤ n → k * p + g p - (k + k) * n ≤ (p - n) * (p - n)
  sq-sub-ge-g {p} {n} n≥0 with total p k
  ... | inj₁ p≤k = from-difference (≤-trans
        (add-nonneg (square-nonneg n) (mul-nonneg (add-nonneg n≥0 n≥0) (to-difference p≤k)))
        (≤-reflexive (solve 3 (λ p n k → n :* n :+ (n :+ n) :* (k :- p)
          := (p :- n) :* (p :- n) :- (k :* p :+ (p :* p :- k :* p) :- (k :+ k) :* n)) refl p n k)))
  ... | inj₂ _ = from-difference (≤-trans (square-nonneg (p - n - k))
        (≤-reflexive (solve 3 (λ p n k → (p :- n :- k) :* (p :- n :- k)
          := (p :- n) :* (p :- n) :- (k :* p :+ (k :* p :- k :* k) :- (k :+ k) :* n)) refl p n k)))

  sum-sq-sub-ge-g : ∀ {N} (p m : Fin N → Carrier) → (∀ i → 0# ≤ m i) →
    k * sum p + sum (λ i → g (p i)) - (k + k) * sum m ≤ sum (λ i → (p i - m i) * (p i - m i))
  sum-sq-sub-ge-g p m m≥0 = ≤-trans (≤-reflexive (sym (begin
      sum (λ i → k * p i + g (p i) - (k + k) * m i)
        ≈⟨ CSum.∑-distrib-+ (λ i → k * p i + g (p i)) (λ i → - ((k + k) * m i)) ⟩
      sum (λ i → k * p i + g (p i)) + sum (λ i → - ((k + k) * m i))
        ≈⟨ +-cong (CSum.∑-distrib-+ (λ i → k * p i) (λ i → g (p i))) (sum-neg (λ i → (k + k) * m i)) ⟩
      sum (λ i → k * p i) + sum (λ i → g (p i)) - sum (λ i → (k + k) * m i)
        ≈⟨ +-cong (+-congʳ (sym (*-distribˡ-sum k p))) (-‿cong (sym (*-distribˡ-sum (k + k) m))) ⟩
      k * sum p + sum (λ i → g (p i)) - (k + k) * sum m ∎)))
    (sum-mono (λ i → sq-sub-ge-g (m≥0 i)))

  -- k_c(p) = c·p − g_c(p) = c² − max(c − p, 0)².
  kc : Carrier → Carrier
  kc p = k * p - g p

  -- k_c is monotone (c ≥ 0 is not needed).
  kc-mono : ∀ {p p′} → p ≤ p′ → kc p ≤ kc p′
  kc-mono {p} {p′} p≤p′ with total p k | total p′ k
  ... | inj₁ p≤k | inj₁ p′≤k = from-difference (≤-trans
        (mul-nonneg (to-difference p≤p′) (add-nonneg (to-difference p≤k) (to-difference p′≤k)))
        (≤-reflexive (solve 3 (λ p q k → (q :- p) :* ((k :- p) :+ (k :- q))
          := (k :* q :- (q :* q :- k :* q)) :- (k :* p :- (p :* p :- k :* p))) refl p p′ k)))
  ... | inj₁ _ | inj₂ _ = from-difference (≤-trans (square-nonneg (k - p))
        (≤-reflexive (solve 3 (λ p q k → (k :- p) :* (k :- p)
          := (k :* q :- (k :* q :- k :* k)) :- (k :* p :- (p :* p :- k :* p))) refl p p′ k)))
  ... | inj₂ k≤p | inj₁ p′≤k = from-difference (≤-trans
        (mul-nonneg (to-difference p′≤k) (to-difference (≤-trans k≤p p≤p′)))
        (≤-reflexive (solve 3 (λ p q k → (k :- q) :* (q :- k)
          := (k :* q :- (q :* q :- k :* q)) :- (k :* p :- (k :* p :- k :* k))) refl p p′ k)))
  ... | inj₂ _ | inj₂ _ = ≤-reflexive (solve 3 (λ p q k → k :* p :- (k :* p :- k :* k) := k :* q :- (k :* q :- k :* k)) refl p p′ k)

------------------------------------------------------------------------
-- Support bound

open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

module Support (zero? : ∀ x → Dec (x ≈ 0#)) where
  open import Algebra.Definitions.RawMonoid (CommutativeRing.+-rawMonoid R) using (_×_)
  open import Data.Nat.Base using (z≤n; s≤s) renaming (_≤_ to _≤ℕ_)
  -- Number of i with qᵢ ≉ 0.
  support : ∀ {n} → (Fin n → Carrier) → ℕ
  support {0ℕ} q = 0
  support {1+ n} q with zero? (q zero)
  ... | yes _ = support (λ i → q (suc i))
  ... | no _ = 1+ (support (λ i → q (suc i)))

  private
    neg-anti : ∀ {x y} → x ≤ y → - y ≤ - x
    neg-anti {x} {y} h = ≤-trans (≤-reflexive (solve 2 (λ x y → :- y := x :+ (:- x :+ :- y)) refl x y))
      (≤-trans (+-mono h ≤-refl) (≤-reflexive (solve 2 (λ x y → y :+ (:- x :+ :- y) := :- x) refl x y)))

    ×-mono : ∀ {m n} {x} → m ≤ℕ n → 0# ≤ x → m × x ≤ n × x
    ×-mono {n = n} z≤n x≥0 = ×-nonneg n x≥0
      where
      ×-nonneg : ∀ n {x} → 0# ≤ x → 0# ≤ n × x
      ×-nonneg 0ℕ h = ≤-refl
      ×-nonneg (1+ n) h = add-nonneg h (×-nonneg n h)
    ×-mono (s≤s m≤n) x≥0 = +-mono ≤-refl (×-mono m≤n x≥0)

    -- k² on the support, 0 off it.
    penalty : Carrier → Carrier → Carrier
    penalty k q with zero? q
    ... | yes _ = 0#
    ... | no _ = k * k

    penalty-sum : ∀ k {n} (q : Fin n → Carrier) → sum (λ i → penalty k (q i)) ≈ support q × (k * k)
    penalty-sum k {0ℕ} q = refl
    penalty-sum k {1+ n} q with zero? (q zero)
    ... | yes _ = trans (+-identityˡ _) (penalty-sum k (λ i → q (suc i)))
    ... | no _ = +-congˡ (penalty-sum k (λ i → q (suc i)))

    pointwise : ∀ k q → (k + k) * q - penalty k q ≤ q * q
    pointwise k q with zero? q
    ... | yes q≈0 = ≤-reflexive (trans (+-cong (trans (*-congˡ q≈0) (zeroʳ _)) (sym 0≈-0)) (trans (+-identityʳ 0#)
                      (sym (trans (*-congʳ q≈0) (zeroˡ q)))))
      where 0≈-0 = sym (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))
    ... | no _ = from-difference (≤-trans (square-nonneg (q - k)) (≤-reflexive
          (solve 2 (λ k q → (q :- k) :* (q :- k) := q :* q :- ((k :+ k) :* q :- k :* k)) refl k q)))

  support-bound : ∀ k {n} (q : Fin n → Carrier) b → support q ≤ℕ b →
    (k + k) * sum q - b × (k * k) ≤ sum (λ i → q i * q i)
  support-bound k q b supp≤b = ≤-trans
    (+-mono ≤-refl (neg-anti (×-mono supp≤b (square-nonneg k))))
    (≤-trans (≤-reflexive (begin
        (k + k) * sum q - support q × (k * k)
          ≈⟨ +-cong (*-distribˡ-sum (k + k) q) (-‿cong (sym (penalty-sum k q))) ⟩
        sum (λ i → (k + k) * q i) - sum (λ i → penalty k (q i))
          ≈⟨ trans (+-congˡ (sym (sum-neg (λ i → penalty k (q i))))) (sym (CSum.∑-distrib-+ (λ i → (k + k) * q i) (λ i → - penalty k (q i)))) ⟩
        sum (λ i → (k + k) * q i - penalty k (q i)) ∎))
      (sum-mono (λ i → pointwise k (q i))))

  private
    pointwise-diff : ∀ {k} p {m} → 0# ≤ k → 0# ≤ m →
      (k + k) * p - ((k + k) + (k + k)) * m - penalty k p ≤ (p - m) * (p - m)
    pointwise-diff {k} p {m} k≥0 m≥0 with zero? p
    ... | yes p≈0 = ≤-trans (≤-reflexive (+-congʳ (+-congʳ (*-congˡ p≈0))))
          (≤-trans (from-difference (≤-trans (add-nonneg (square-nonneg m) (mul-nonneg (add-nonneg k2 k2) m≥0))
            (≤-reflexive (solve 2 (λ k m → m :* m :+ ((k :+ k) :+ (k :+ k)) :* m
              := (con (+ 0) :- m) :* (con (+ 0) :- m) :- ((k :+ k) :* con (+ 0) :- ((k :+ k) :+ (k :+ k)) :* m :- con (+ 0))) refl k m))))
          (≤-reflexive (*-cong (+-congʳ (sym p≈0)) (+-congʳ (sym p≈0)))))
      where k2 = add-nonneg k≥0 k≥0
    ... | no _ = from-difference (≤-trans (add-nonneg (square-nonneg (p - m - k)) (mul-nonneg (add-nonneg k≥0 k≥0) m≥0))
          (≤-reflexive (solve 3 (λ k p m → (p :- m :- k) :* (p :- m :- k) :+ (k :+ k) :* m
            := (p :- m) :* (p :- m) :- ((k :+ k) :* p :- ((k :+ k) :+ (k :+ k)) :* m :- k :* k)) refl k p m)))

  -- With c = 2k: 2kΣp − r·k² − 4kΣm ≤ Σ(p − m)² when at most r of the pᵢ
  -- are nonzero.
  sum-sq-diff-lower : ∀ {k} {n} (p m : Fin n → Carrier) r → 0# ≤ k → (∀ i → 0# ≤ m i) → support p ≤ℕ r →
    (k + k) * sum p - r × (k * k) - ((k + k) + (k + k)) * sum m ≤ sum (λ i → (p i - m i) * (p i - m i))
  sum-sq-diff-lower {k} p m r k≥0 m≥0 supp≤r = ≤-trans
    (+-mono (+-mono ≤-refl (neg-anti (×-mono supp≤r (square-nonneg k)))) ≤-refl)
    (≤-trans (≤-reflexive (begin
        (k + k) * sum p - support p × (k * k) - k4 * sum m
          ≈⟨ +-cong (+-cong (*-distribˡ-sum (k + k) p) (-‿cong (sym (penalty-sum k p)))) (-‿cong (*-distribˡ-sum k4 m)) ⟩
        sum (λ i → (k + k) * p i) - sum (λ i → penalty k (p i)) - sum (λ i → k4 * m i)
          ≈⟨ solve 3 (λ a b c → a :- b :- c := a :- c :- b) refl _ _ _ ⟩
        sum (λ i → (k + k) * p i) - sum (λ i → k4 * m i) - sum (λ i → penalty k (p i))
          ≈⟨ +-cong (+-congˡ (sym (sum-neg (λ i → k4 * m i)))) (sym (sum-neg (λ i → penalty k (p i)))) ⟩
        sum (λ i → (k + k) * p i) + sum (λ i → - (k4 * m i)) + sum (λ i → - penalty k (p i))
          ≈⟨ +-congʳ (sym (CSum.∑-distrib-+ (λ i → (k + k) * p i) (λ i → - (k4 * m i)))) ⟩
        sum (λ i → (k + k) * p i - k4 * m i) + sum (λ i → - penalty k (p i))
          ≈⟨ sym (CSum.∑-distrib-+ (λ i → (k + k) * p i - k4 * m i) (λ i → - penalty k (p i))) ⟩
        sum (λ i → (k + k) * p i - k4 * m i - penalty k (p i)) ∎))
      (sum-mono (λ i → pointwise-diff (p i) k≥0 (m≥0 i))))
    where k4 = (k + k) + (k + k)
