{-# OPTIONS --safe --without-K #-}
-- Two conditionally independent copies sharing a history.
--
-- For a joint weight J(x, h) ≥ 0 with row weights w(h) = Σ_x J(x, h), put
--   C(x, x′, h) = J(x, h)·J(x′, h)/w(h)   if w(h) ≠ 0,   0 otherwise
-- (`copies`). Then
--   * Σ_x′ C(x, x′, h) = J(x, h) and Σ_x C(x, x′, h) = J(x′, h): both
--     (copy, history) marginals are J (`marginalˡ`, `marginalʳ`); so C has
--     the total mass of J;
--   * on a row with w(h) ≠ 0, C(x, x′, h)·w(h) = J(x, h)·J(x′, h)
--     (`independent`): given h the copies are independent, each with the
--     conditional law J(·, h)/w(h).
-- A zero row has J(x, h) = 0 for all x by nonnegativity (`zero-row`), so
-- no division by zero occurs. This does not model two executions that
-- share hidden randomness; use their actual joint law for those.
-- Source: pfr 33488bf, PFR/ForMathlib/ConditionalIndependence.lean,
--   `condIndep_copies` (finite rational counterpart, not a port).
module Rational.ConditionalCopies where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_; 1/_; ≢-nonZero)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (yes; no)
import Algebra.Bundles
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality
open import Algebra.Properties.CommutativeMonoid.Sum QP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeRing.semiring QP.+-*-commutativeRing) using (*-distribˡ-sum; *-distribʳ-sum)

private
  -- Nonnegative terms with zero sum are zero.
  zero-terms : ∀ {n} (f : Fin n → ℚ) → (∀ i → 0ℚ ≤ f i) → sum f ≡ 0ℚ → ∀ i → f i ≡ 0ℚ
  zero-terms {suc n} f nn s i = go i
    where
    rest-nonneg : 0ℚ ≤ sum (λ j → f (Fin.suc j))
    rest-nonneg = nonneg-sum (λ j → f (Fin.suc j)) (λ j → nn (Fin.suc j))
      where
      nonneg-sum : ∀ {k} (g : Fin k → ℚ) → (∀ j → 0ℚ ≤ g j) → 0ℚ ≤ sum g
      nonneg-sum {zero} g _ = QP.≤-refl
      nonneg-sum {suc k} g h = QP.+-mono-≤ (h Fin.zero) (nonneg-sum (λ j → g (Fin.suc j)) (λ j → h (Fin.suc j)))
    head-zero : f Fin.zero ≡ 0ℚ
    head-zero = QP.≤-antisym (QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ _))) (QP.≤-trans (QP.+-monoʳ-≤ (f Fin.zero) rest-nonneg) (QP.≤-reflexive s))) (nn Fin.zero)
    go : ∀ i → f i ≡ 0ℚ
    go Fin.zero = head-zero
    go (Fin.suc i) = zero-terms (λ j → f (Fin.suc j)) (λ j → nn (Fin.suc j))
      (trans (sym (QP.+-identityˡ _)) (trans (cong (_+ sum (λ j → f (Fin.suc j))) (sym head-zero)) s)) i

module _ {X H : ℕ} (J : Fin X → Fin H → ℚ) (J-nonneg : ∀ x h → 0ℚ ≤ J x h) where

  w : Fin H → ℚ
  w h = sum (λ x → J x h)

  zero-row : ∀ h → w h ≡ 0ℚ → ∀ x → J x h ≡ 0ℚ
  zero-row h z = zero-terms (λ x → J x h) (λ x → J-nonneg x h) z

  copies : Fin X → Fin X → Fin H → ℚ
  copies x x′ h with w h QP.≟ 0ℚ
  ... | yes _ = 0ℚ
  ... | no ne = J x h * J x′ h * 1/_ (w h) {{≢-nonZero ne}}

  private
    zeros : ∀ {n} → sum {n} (λ _ → 0ℚ) ≡ 0ℚ
    zeros {zero} = refl
    zeros {suc n} = trans (QP.+-identityˡ _) (zeros {n})


  marginalˡ : ∀ x h → sum (λ x′ → copies x x′ h) ≡ J x h
  marginalˡ x h with w h QP.≟ 0ℚ
  ... | yes z = trans (zeros {X}) (sym (zero-row h z x))
  ... | no ne = begin
    sum (λ x′ → J x h * J x′ h * i)       ≡⟨ sum-cong-≋ {X} (λ x′ → solve-∀′ (J x h) (J x′ h) i) ⟩
    sum (λ x′ → J x′ h * (J x h * i))     ≡⟨ sym (*-distribʳ-sum {X} (J x h * i) (λ x′ → J x′ h)) ⟩
    w h * (J x h * i)                     ≡⟨ solve-∀″ (w h) (J x h) i ⟩
    J x h * (w h * i)                     ≡⟨ trans (cong (J x h *_) (QP.*-inverseʳ (w h) {{≢-nonZero ne}})) (QP.*-identityʳ _) ⟩
    J x h ∎
    where
    open ≡-Reasoning
    i = 1/_ (w h) {{≢-nonZero ne}}
    solve-∀′ : ∀ a b c → a * b * c ≡ b * (a * c)
    solve-∀′ = solve-∀
    solve-∀″ : ∀ a b c → a * (b * c) ≡ b * (a * c)
    solve-∀″ = solve-∀

  marginalʳ : ∀ x′ h → sum (λ x → copies x x′ h) ≡ J x′ h
  marginalʳ x′ h with w h QP.≟ 0ℚ
  ... | yes z = trans (zeros {X}) (sym (zero-row h z x′))
  ... | no ne = begin
    sum (λ x → J x h * J x′ h * i)        ≡⟨ sum-cong-≋ {X} (λ x → solve-∀′ (J x h) (J x′ h) i) ⟩
    sum (λ x → J x h * (J x′ h * i))      ≡⟨ sym (*-distribʳ-sum {X} (J x′ h * i) (λ x → J x h)) ⟩
    w h * (J x′ h * i)                    ≡⟨ solve-∀″ (w h) (J x′ h) i ⟩
    J x′ h * (w h * i)                    ≡⟨ trans (cong (J x′ h *_) (QP.*-inverseʳ (w h) {{≢-nonZero ne}})) (QP.*-identityʳ _) ⟩
    J x′ h ∎
    where
    open ≡-Reasoning
    i = 1/_ (w h) {{≢-nonZero ne}}
    solve-∀′ : ∀ a b c → a * b * c ≡ a * (b * c)
    solve-∀′ = solve-∀
    solve-∀″ : ∀ a b c → a * (b * c) ≡ b * (a * c)
    solve-∀″ = solve-∀

  independent : ∀ x x′ h → w h ≢ 0ℚ → copies x x′ h * w h ≡ J x h * J x′ h
  independent x x′ h nz with w h QP.≟ 0ℚ
  ... | yes z = ⊥-elim (nz z)
  ... | no ne = trans (QP.*-assoc (J x h * J x′ h) (1/_ (w h) {{≢-nonZero ne}}) (w h)) (trans (cong (J x h * J x′ h *_) (QP.*-inverseˡ (w h) {{≢-nonZero ne}})) (QP.*-identityʳ _))
