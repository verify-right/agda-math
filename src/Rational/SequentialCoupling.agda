{-# OPTIONS --safe --without-K #-}
-- Sequential extension of couplings.
--
-- Two two-stage experiments: s ~ p then t ~ K(s), and s ~ q then
-- t ~ L(s), with joint laws (p ⋉ K)(s, t) = p(s)·K(s, t) and q ⋉ L.
-- Given a coupling C₀ of p and q and, for every shared history s, a
-- coupling D(s) of K(s) and L(s), glue them:
--   J((s, t), (s′, t′)) = C₀(s, s′) · D(s)(t, t′)           if s = s′,
--                       = C₀(s, s′) · K(s, t) · L(s′, t′)   otherwise.
-- J is a coupling of p ⋉ K and q ⋉ L (`left-marginal`, `right-marginal`,
-- `J-nonneg`), and its disagreement mass is exactly
--   Pr_J[(s, t) ≠ (s′, t′)] = Pr_{C₀}[s ≠ s′] + Σ_s C₀(s, s)·δ(s)
-- with δ(s) = Pr_{D(s)}[t ≠ t′] (`mismatch`). Since C₀(s, s) ≤ p(s),
--   Pr_J[disagree] ≤ Pr_{C₀}[s ≠ s′] + E_p[δ]                  (`mismatch-bound`).
-- With the coupling inequality (agda-probability `coupling-bound`) this
-- bounds the statistical distance of the joint laws. On flattened
-- histories Fin (n·m) the glued law is again a `Coupling` (`flat`) with the
-- same disagreement mass (`flat-mismatch`), so it can serve as the first
-- stage of the next step. Applying the construction once per step gives
-- the t-step bound
--   SD ≤ SD(P₀, Q₀) + Σ_{i<t} E_{h∼Pᵢ} δᵢ(h)
-- of a sequential experiment; no independence between steps is needed.
-- Source: ePrint 2026/2880, Theorem 1 and Appendix D.1 (sequential
--   coupling for shared-history simulation); the gluing construction is
--   standard (T. Lindvall, Lectures on the Coupling Method, Wiley, 1992,
--   Chapter I).
-- Related: agda-probability 5342b92, src/Probability/Distance.agda
--   (`Coupling`, `coupling-bound`); `Rational.CommonPartCoupling` gives
--   the optimal one-step couplings C₀ and D(s).
module Rational.SequentialCoupling where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _*_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable using (Dec; does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.Rational
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring semiring) using (∑-distrib-+)
open import Probability.Distance using (Coupling; joint; joint-nonneg; first-marginal; second-marginal; differ)

private
  nonneg-* : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x * y
  nonneg-* {x} {y} 0≤x 0≤y = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg x {{ℚ.nonNegative 0≤x}} y {{ℚ.nonNegative 0≤y}}}}

  sum-nonneg : ∀ {n} (f : Fin n → ℚ) → (∀ i → 0ℚ ≤ f i) → 0ℚ ≤ sum f
  sum-nonneg {zero} f h = QP.≤-refl
  sum-nonneg {suc n} f h = QP.+-mono-≤ (h zero) (sum-nonneg (λ i → f (suc i)) (λ i → h (suc i)))

  -- One nonnegative term is at most the sum.
  term-≤-sum : ∀ {n} (f : Fin n → ℚ) → (∀ i → 0ℚ ≤ f i) → ∀ s → f s ≤ sum f
  term-≤-sum {suc n} f h zero = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ (f zero))))
    (QP.+-mono-≤ (QP.≤-refl {f zero}) (sum-nonneg (λ i → f (suc i)) (λ i → h (suc i))))
  term-≤-sum {suc n} f h (suc s) = QP.≤-trans (term-≤-sum (λ i → f (suc i)) (λ i → h (suc i)) s)
    (QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityˡ _))) (QP.+-mono-≤ (h zero) QP.≤-refl))

  self : ∀ {n} (s : Fin n) → does (s ≟ s) ≡ true
  self s with s ≟ s
  ... | yes _ = refl
  ... | no ne with () ← ne refl

  Σ-cong : ∀ {n} {f g : Fin n → ℚ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
  Σ-cong {n} e = sum-cong-≋ {n} e

module _ {n m : ℕ} {p q : Weights n} {K L : Matrix n m}
  (C₀ : Coupling p q) (D : ∀ s → Coupling (K s) (L s))
  (K-total : ∀ s → sum (K s) ≡ 1ℚ) (L-total : ∀ s → sum (L s) ≡ 1ℚ)
  (K-nonneg : ∀ s t → 0ℚ ≤ K s t) (L-nonneg : ∀ s t → 0ℚ ≤ L s t)
  where

  -- The continuation coupling at a pair of histories.
  glueD : ∀ s s′ → Dec (s ≡ s′) → Fin m → Fin m → ℚ
  glueD s .s (yes refl) t t′ = joint (D s) t t′
  glueD s s′ (no _) t t′ = K s t * L s′ t′

  glue : Fin n → Fin n → Fin m → Fin m → ℚ
  glue s s′ = glueD s s′ (s ≟ s′)

  private
    off-first : ∀ s s′ t → sum (λ t′ → K s t * L s′ t′) ≡ K s t
    off-first s s′ t = trans (sym (*-distribˡ-sum {m} (K s t) (L s′))) (trans (cong (K s t *_) (L-total s′)) (QP.*-identityʳ _))

    off-second : ∀ s s′ t′ → sum (λ t → K s t * L s′ t′) ≡ L s′ t′
    off-second s s′ t′ = trans (sym (*-distribʳ-sum {m} (L s′ t′) (K s))) (trans (cong (_* L s′ t′) (K-total s)) (QP.*-identityˡ _))

  glue-first : ∀ s s′ t → sum (λ t′ → glue s s′ t t′) ≡ K s t
  glue-first s s′ t = go (s ≟ s′)
    where
    go : ∀ d → sum (λ t′ → glueD s s′ d t t′) ≡ K s t
    go (yes refl) = first-marginal (D s) t
    go (no _) = off-first s s′ t

  glue-second : ∀ s s′ t′ → sum (λ t → glue s s′ t t′) ≡ L s′ t′
  glue-second s s′ t′ = go (s ≟ s′)
    where
    go : ∀ d → sum (λ t → glueD s s′ d t t′) ≡ L s′ t′
    go (yes refl) = second-marginal (D s) t′
    go (no _) = off-second s s′ t′

  glue-nonneg : ∀ s s′ t t′ → 0ℚ ≤ glue s s′ t t′
  glue-nonneg s s′ t t′ = go (s ≟ s′)
    where
    go : ∀ d → 0ℚ ≤ glueD s s′ d t t′
    go (yes refl) = joint-nonneg (D s) t t′
    go (no _) = nonneg-* (K-nonneg s t) (L-nonneg s′ t′)

  -- The glued joint law.
  J : Fin n → Fin m → Fin n → Fin m → ℚ
  J s t s′ t′ = joint C₀ s s′ * glue s s′ t t′

  J-nonneg : ∀ s t s′ t′ → 0ℚ ≤ J s t s′ t′
  J-nonneg s t s′ t′ = nonneg-* (joint-nonneg C₀ s s′) (glue-nonneg s s′ t t′)

  left-marginal : ∀ s t → sum (λ s′ → sum (λ t′ → J s t s′ t′)) ≡ p s * K s t
  left-marginal s t = trans (Σ-cong {n} (λ s′ → trans (sym (*-distribˡ-sum {m} (joint C₀ s s′) (glue s s′ t)))
      (cong (joint C₀ s s′ *_) (glue-first s s′ t))))
    (trans (sym (*-distribʳ-sum {n} (K s t) (joint C₀ s))) (cong (_* K s t) (first-marginal C₀ s)))

  right-marginal : ∀ s′ t′ → sum (λ s → sum (λ t → J s t s′ t′)) ≡ q s′ * L s′ t′
  right-marginal s′ t′ = trans (Σ-cong {n} (λ s → trans (sym (*-distribˡ-sum {m} (joint C₀ s s′) (λ t → glue s s′ t t′)))
      (cong (joint C₀ s s′ *_) (glue-second s s′ t′))))
    (trans (sym (*-distribʳ-sum {n} (L s′ t′) (λ s → joint C₀ s s′))) (cong (_* L s′ t′) (second-marginal C₀ s′)))

  ----------------------------------------------------------------------
  -- Disagreement mass.

  -- [(s, t) ≠ (s′, t′)].
  differ₂ : Fin n → Fin m → Fin n → Fin m → ℚ
  differ₂ s t s′ t′ = indicator (not (does (s ≟ s′) ∧ does (t ≟ t′)))

  -- Disagreement of the continuation coupling at history s.
  δ : Fin n → ℚ
  δ s = E₂ (joint (D s)) differ

  mismatch-mass : ℚ
  mismatch-mass = sum (λ s → sum (λ s′ → sum (λ t → sum (λ t′ → J s t s′ t′ * differ₂ s t s′ t′))))

  private
    -- At a pair of histories: δ(s) on the diagonal, 1 off it.
    local : Fin n → Fin n → ℚ
    local s s′ = sum (λ t → sum (λ t′ → glue s s′ t t′ * differ₂ s t s′ t′))

    local-at : ∀ s s′ (d : Dec (s ≡ s′)) →
      sum (λ t → sum (λ t′ → glueD s s′ d t t′ * indicator (not (does d ∧ does (t ≟ t′)))))
        ≡ indicator (not (does d)) + indicator (does d) * δ s
    local-at s .s (yes refl) = sym (trans (QP.+-identityˡ _) (QP.*-identityˡ (δ s)))
    local-at s s′ (no _) = trans (Σ-cong {m} (λ t → trans (Σ-cong {m} (λ t′ → QP.*-identityʳ _)) (off-first s s′ t)))
      (trans (K-total s) (sym (trans (cong (1ℚ +_) (QP.*-zeroˡ (δ s))) (QP.+-identityʳ 1ℚ))))

    local-value : ∀ s s′ → local s s′ ≡ differ s s′ + I s s′ * δ s
    local-value s s′ = trans (local-at s s′ (s ≟ s′)) (cong (λ x → differ s s′ + x * δ s) (sym (I-decide s s′)))

    pull : ∀ s s′ → sum (λ t → sum (λ t′ → J s t s′ t′ * differ₂ s t s′ t′)) ≡ joint C₀ s s′ * local s s′
    pull s s′ = trans (Σ-cong {m} (λ t → trans (Σ-cong {m} (λ t′ → QP.*-assoc (joint C₀ s s′) _ _))
        (sym (*-distribˡ-sum {m} (joint C₀ s s′) (λ t′ → glue s s′ t t′ * differ₂ s t s′ t′)))))
      (sym (*-distribˡ-sum {m} (joint C₀ s s′) (λ t → sum (λ t′ → glue s s′ t t′ * differ₂ s t s′ t′))))

    split-pair : ∀ c x y → c * (x + y) ≡ c * x + c * y
    split-pair = solve-∀

    reassoc : ∀ c i d → c * (i * d) ≡ (c * i) * d
    reassoc = solve-∀

  -- The exact disagreement mass.
  mismatch : mismatch-mass ≡ E₂ (joint C₀) differ + sum (λ s → joint C₀ s s * δ s)
  mismatch = trans (Σ-cong {n} (λ s → trans (Σ-cong {n} (λ s′ → trans (pull s s′)
      (trans (cong (joint C₀ s s′ *_) (local-value s s′)) (split-pair (joint C₀ s s′) (differ s s′) (I s s′ * δ s)))))
      (∑-distrib-+ {n} (λ s′ → joint C₀ s s′ * differ s s′) (λ s′ → joint C₀ s s′ * (I s s′ * δ s)))))
    (trans (∑-distrib-+ {n} (λ s → sum (λ s′ → joint C₀ s s′ * differ s s′)) (λ s → sum (λ s′ → joint C₀ s s′ * (I s s′ * δ s))))
    (cong (E₂ (joint C₀) differ +_) (Σ-cong {n} (λ s → trans (Σ-cong {n} (λ s′ → trans (reassoc (joint C₀ s s′) (I s s′) (δ s))
      (cong (_* δ s) (QP.*-comm (joint C₀ s s′) (I s s′)))))
      (trans (sym (*-distribʳ-sum {n} (δ s) (λ s′ → I s s′ * joint C₀ s s′))) (cong (_* δ s) (delta-left s (joint C₀ s))))))))

  -- C₀(s, s) ≤ p(s) gives the bound by the expected local disagreement.
  mismatch-bound : (∀ s → 0ℚ ≤ δ s) → mismatch-mass ≤ E₂ (joint C₀) differ + sum (λ s → p s * δ s)
  mismatch-bound δ-nonneg = QP.≤-trans (QP.≤-reflexive mismatch) (QP.+-mono-≤ (QP.≤-refl {E₂ (joint C₀) differ})
    (sum-mono {n} λ s → QP.*-monoʳ-≤-nonNeg (δ s) {{ℚ.nonNegative (δ-nonneg s)}}
      (QP.≤-trans (term-≤-sum (joint C₀ s) (joint-nonneg C₀ s) s) (QP.≤-reflexive (first-marginal C₀ s)))))

  δ-nonneg : ∀ s → 0ℚ ≤ δ s
  δ-nonneg s = sum-nonneg _ λ t → sum-nonneg _ λ t′ → nonneg-* (joint-nonneg (D s) t t′) (indicator-nonneg (not (does (t ≟ t′))))

  ----------------------------------------------------------------------
  -- The glued coupling on flattened histories Fin (n·m).

  private
    open import Data.Fin.Base using (combine; remQuot)
    open import Data.Fin.Properties using (remQuot-combine; combine-injective)
    open import Data.Product.Base using (_,_; proj₁; proj₂)
    open import Counting.WeightedFinite (CommutativeSemiring.+-commutativeMonoid semiring) using (sum-combine)

    pair : Fin (n ℕ.* m) → Fin n Data.Product.Base.× Fin m
    pair = remQuot m

  -- The joint law (s, t) ↦ p(s)·K(s, t) on Fin (n·m).
  flatˡ flatʳ : Weights (n ℕ.* m)
  flatˡ k = p (proj₁ (pair k)) * K (proj₁ (pair k)) (proj₂ (pair k))
  flatʳ k = q (proj₁ (pair k)) * L (proj₁ (pair k)) (proj₂ (pair k))

  private
    Jf : Fin (n ℕ.* m) → Fin (n ℕ.* m) → ℚ
    Jf k k′ = J (proj₁ (pair k)) (proj₂ (pair k)) (proj₁ (pair k′)) (proj₂ (pair k′))

    -- Σ_{k < n·m} F(pair k) = Σ_s Σ_t F(s, t).
    flat-sum : ∀ (F : Fin n → Fin m → ℚ) → sum {n ℕ.* m} (λ k → F (proj₁ (pair k)) (proj₂ (pair k))) ≡ sum {n} (λ s → sum {m} (λ t → F s t))
    flat-sum F = trans (sum-combine n m (λ k → F (proj₁ (pair k)) (proj₂ (pair k))))
      (Σ-cong {n} (λ s → Σ-cong {m} (λ t → cong (λ x → F (proj₁ x) (proj₂ x)) (remQuot-combine s t))))

  flat : Coupling flatˡ flatʳ
  flat = record
    { joint = Jf
    ; joint-nonneg = λ k k′ → J-nonneg _ _ _ _
    ; first-marginal = λ k → trans (flat-sum (J (proj₁ (pair k)) (proj₂ (pair k)))) (left-marginal _ _)
    ; second-marginal = λ k′ → trans (flat-sum (λ s t → J s t (proj₁ (pair k′)) (proj₂ (pair k′)))) (right-marginal _ _) }

  private
    differ-flat : ∀ s t s′ t′ → differ (combine s t) (combine s′ t′) ≡ differ₂ s t s′ t′
    differ-flat s t s′ t′ with combine {n} {m} s t ≟ combine s′ t′ | s ≟ s′ | t ≟ t′
    ... | yes e | yes _ | yes _ = refl
    ... | yes e | no ne | _ = Data.Empty.⊥-elim (ne (proj₁ (combine-injective s t s′ t′ e)))
      where import Data.Empty
    ... | yes e | yes _ | no ne = Data.Empty.⊥-elim (ne (proj₂ (combine-injective s t s′ t′ e)))
      where import Data.Empty
    ... | no ne | yes refl | yes refl = Data.Empty.⊥-elim (ne refl)
      where import Data.Empty
    ... | no _ | yes _ | no _ = refl
    ... | no _ | no _ | _ = refl

  private
    differ-pair : ∀ k k′ → differ k k′ ≡ differ₂ (proj₁ (pair k)) (proj₂ (pair k)) (proj₁ (pair k′)) (proj₂ (pair k′))
    differ-pair k k′ = trans (cong₂ differ (sym (combine-remQuot {n} m k)) (sym (combine-remQuot {n} m k′))) (differ-flat _ _ _ _)
      where open import Data.Fin.Properties using (combine-remQuot)

  -- Its disagreement mass is that of the glued coupling.
  flat-mismatch : E₂ Jf differ ≡ mismatch-mass
  flat-mismatch = begin≡
    where
    inner : ∀ s t → sum {n ℕ.* m} (λ k′ → J s t (proj₁ (pair k′)) (proj₂ (pair k′)) * differ₂ s t (proj₁ (pair k′)) (proj₂ (pair k′)))
                  ≡ sum {n} (λ s′ → sum {m} (λ t′ → J s t s′ t′ * differ₂ s t s′ t′))
    inner s t = flat-sum (λ s′ t′ → J s t s′ t′ * differ₂ s t s′ t′)
    begin≡ : E₂ Jf differ ≡ mismatch-mass
    begin≡ = trans (Σ-cong {n ℕ.* m} (λ k → Σ-cong {n ℕ.* m} (λ k′ → cong (Jf k k′ *_) (differ-pair k k′))))
      (trans (flat-sum (λ s t → sum {n ℕ.* m} (λ k′ → J s t (proj₁ (pair k′)) (proj₂ (pair k′)) * differ₂ s t (proj₁ (pair k′)) (proj₂ (pair k′)))))
      (trans (Σ-cong {n} (λ s → Σ-cong {m} (λ t → inner s t)))
      (Σ-cong {n} (λ s → ∑-comm {m} {n} (λ t s′ → sum {m} (λ t′ → J s t s′ t′ * differ₂ s t s′ t′))))))
