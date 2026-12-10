{-# OPTIONS --safe --without-K #-}
-- The common-part (maximal) coupling of two rational distributions.
--
-- For p, q on Fin n with Σp = Σq = 1, put a(x) = min(p(x), q(x)) and
-- d = 1 − Σa. Then
--   2d = Σ_x |p(x) − q(x)|                         (`distance`),
-- so d is the statistical distance. For d ≠ 0 the explicit coupling
--   C(x, y) = [x = y]·a(x) + (p(x) − a(x))(q(y) − a(y))/d
-- has marginals p and q (`left-marginal`, `right-marginal`) and puts mass
-- exactly d off the diagonal (`mismatch`): the residuals p − a and q − a
-- have disjoint supports, so the second term vanishes on the diagonal.
-- If d = 0 then p = q (`Diagonal.equal`) and the diagonal coupling has
-- mismatch 0. No real-valued optimization is involved.
-- Source: ePrint 2026/2880, Theorem 1 and Appendix D.1; the coupling is
--   standard (Lindvall, Lectures on the Coupling Method, 1992, I.5).
-- Related: agda-probability 5342b92, Probability/Distance.agda
--   (`Coupling`, `coupling-bound`: the converse inequality).
module Rational.CommonPartCoupling where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Rational.Base
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (does)
import Relation.Nullary
open import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing QP.+-*-commutativeRing using (semiring; +-commutativeMonoid; ring)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Matrix.Ring ring using (sum-neg)
open import Combinatorics.IndependentDraws (CommutativeRing.commutativeSemiring QP.+-*-commutativeRing) using (delta)

module _ {n : ℕ} (p q : Fin n → ℚ) (p-sum : sum p ≡ 1ℚ) (q-sum : sum q ≡ 1ℚ) where

  a : Fin n → ℚ
  a x = p x ⊓ q x

  d : ℚ
  d = 1ℚ - sum a

  private
    Σ-cong : ∀ {f g : Fin n → ℚ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
    Σ-cong {f} {g} e = CM.sum-cong-≋ {n} {f} {g} e

    Σ-+ : (f g : Fin n → ℚ) → sum (λ i → f i + g i) ≡ sum f + sum g
    Σ-+ f g = CM.∑-distrib-+ f g

    Σ-neg : (f : Fin n → ℚ) → sum (λ i → - f i) ≡ - sum f
    Σ-neg = sum-neg

    -- Σ (f − g) = Σ f − Σ g.
    Σ-- : (f g : Fin n → ℚ) → sum (λ i → f i - g i) ≡ sum f - sum g
    Σ-- f g = trans (Σ-+ f (λ i → - g i)) (cong (sum f +_) (Σ-neg g))

    gap : ∀ {x y} → x ≤ y → 0ℚ ≤ y - x
    gap {x} {y} h = subst (_≤ y - x) (QP.+-inverseʳ x) (QP.+-monoˡ-≤ (- x) h)

    -- |p − q| = p + q − 2 min(p, q).
    abs-min : ∀ x y → ∣ x - y ∣ ≡ x + y - (x ⊓ y + x ⊓ y)
    abs-min x y with QP.≤-total x y
    ... | inj₁ x≤y = trans (sym (QP.∣-p∣≡∣p∣ (x - y)))
        (trans (cong ∣_∣ (solve 2 (λ x y → :- (x :- y) := y :- x) refl x y)) (trans (QP.0≤p⇒∣p∣≡p (gap x≤y))
          (trans (solve 2 (λ x y → y :- x := x :+ y :- (x :+ x)) refl x y) (cong (λ m → x + y - (m + m)) (sym (QP.p≤q⇒p⊓q≡p x≤y))))))
    ... | inj₂ y≤x = trans (QP.0≤p⇒∣p∣≡p (gap y≤x))
        (trans (solve 2 (λ x y → x :- y := x :+ y :- (y :+ y)) refl x y) (cong (λ m → x + y - (m + m)) (sym (QP.p≥q⇒p⊓q≡q y≤x))))

  distance : d + d ≡ sum (λ x → ∣ p x - q x ∣)
  distance = sym (begin
    sum (λ x → ∣ p x - q x ∣)                       ≡⟨ Σ-cong (λ x → abs-min (p x) (q x)) ⟩
    sum (λ x → p x + q x - (a x + a x))             ≡⟨ Σ-- (λ x → p x + q x) (λ x → a x + a x) ⟩
    sum (λ x → p x + q x) - sum (λ x → a x + a x)   ≡⟨ cong₂ _-_ (trans (Σ-+ p q) (cong₂ _+_ p-sum q-sum)) (Σ-+ a a) ⟩
    1ℚ + 1ℚ - (sum a + sum a)                       ≡⟨ solve 1 (λ s → con (Data.Integer.Base.+ 1) :+ con (Data.Integer.Base.+ 1) :- (s :+ s) := (con (Data.Integer.Base.+ 1) :- s) :+ (con (Data.Integer.Base.+ 1) :- s)) refl (sum a) ⟩
    d + d ∎)
    where open ≡-Reasoning
          import Data.Integer.Base

  [_≟?_] : Fin n → Fin n → ℚ
  [ x ≟? y ] = if does (x ≟ y) then 1ℚ else 0ℚ

  private
    swap : ∀ x y → [ x ≟? y ] ≡ [ y ≟? x ]
    swap x y = cong (λ b → if b then 1ℚ else 0ℚ) (does-⇔ sym sym (x ≟ y) (y ≟ x))
      where open import Counting.Finite using (does-⇔)

    -- The residuals have disjoint supports.
    disjoint : ∀ x → (p x - a x) * (q x - a x) ≡ 0ℚ
    disjoint x with QP.≤-total (p x) (q x)
    ... | inj₁ h rewrite QP.p≤q⇒p⊓q≡p h = trans (cong (_* (q x - p x)) (QP.+-inverseʳ (p x))) (QP.*-zeroˡ (q x - p x))
    ... | inj₂ h rewrite QP.p≥q⇒p⊓q≡q h = trans (cong ((p x - q x) *_) (QP.+-inverseʳ (q x))) (QP.*-zeroʳ (p x - q x))

    residual : sum (λ y → q y - a y) ≡ d
    residual = trans (Σ-- q a) (cong (_- sum a) q-sum)

    residualᵖ : sum (λ x → p x - a x) ≡ d
    residualᵖ = trans (Σ-- p a) (cong (_- sum a) p-sum)

  module Coupling .{{_ : NonZero d}} where
    C : Fin n → Fin n → ℚ
    C x y = [ x ≟? y ] * a y + (p x - a x) * (q y - a y) * 1/ d

    private
      spread : ∀ (f : Fin n → ℚ) → sum f ≡ d → sum (λ y → f y * 1/ d) ≡ 1ℚ
      spread f e = trans (sym (*-distribʳ-sum (1/ d) f)) (trans (cong (_* 1/ d) e) (QP.*-inverseʳ d))

    left-marginal : ∀ x → sum (λ y → C x y) ≡ p x
    left-marginal x = begin
      sum (λ y → C x y)
        ≡⟨ Σ-+ (λ y → [ x ≟? y ] * a y) (λ y → (p x - a x) * (q y - a y) * 1/ d) ⟩
      sum (λ y → [ x ≟? y ] * a y) + sum (λ y → (p x - a x) * (q y - a y) * 1/ d)
        ≡⟨ cong₂ _+_ (trans (Σ-cong (λ y → cong (_* a y) (swap x y))) (delta x a))
             (trans (Σ-cong (λ y → QP.*-assoc (p x - a x) (q y - a y) (1/ d))) (trans (sym (*-distribˡ-sum (p x - a x) (λ y → (q y - a y) * 1/ d))) (cong ((p x - a x) *_) (spread (λ y → q y - a y) residual)))) ⟩
      a x + (p x - a x) * 1ℚ
        ≡⟨ solve 2 (λ a p → a :+ (p :- a) :* con (Data.Integer.Base.+ 1) := p) refl (a x) (p x) ⟩
      p x ∎
      where open ≡-Reasoning
            import Data.Integer.Base

    right-marginal : ∀ y → sum (λ x → C x y) ≡ q y
    right-marginal y = begin
      sum (λ x → C x y)
        ≡⟨ Σ-+ (λ x → [ x ≟? y ] * a y) (λ x → (p x - a x) * (q y - a y) * 1/ d) ⟩
      sum (λ x → [ x ≟? y ] * a y) + sum (λ x → (p x - a x) * (q y - a y) * 1/ d)
        ≡⟨ cong₂ _+_ (trans (Σ-cong (λ x → on-diagonal x)) (delta y a))
             (trans (Σ-cong (λ x → regroup (p x - a x) (q y - a y) (1/ d))) (trans (sym (*-distribˡ-sum (q y - a y) (λ x → (p x - a x) * 1/ d))) (cong ((q y - a y) *_) (spread (λ x → p x - a x) residualᵖ)))) ⟩
      a y + (q y - a y) * 1ℚ
        ≡⟨ solve 2 (λ a q → a :+ (q :- a) :* con (Data.Integer.Base.+ 1) := q) refl (a y) (q y) ⟩
      q y ∎
      where
      open ≡-Reasoning
      import Data.Integer.Base
      on-diagonal : ∀ x → [ x ≟? y ] * a y ≡ [ x ≟? y ] * a x
      on-diagonal x with x ≟ y
      ... | Relation.Nullary.yes refl = refl
      ... | Relation.Nullary.no _ = trans (QP.*-zeroˡ (a y)) (sym (QP.*-zeroˡ (a x)))
      regroup : ∀ u v w → u * v * w ≡ v * (u * w)
      regroup u v w = solve 3 (λ u v w → u :* v :* w := v :* (u :* w)) refl u v w

    -- Mass off the diagonal: Σ C − Σ_x C(x, x) = d.
    mismatch : sum (λ x → sum (λ y → C x y)) - sum (λ x → C x x) ≡ d
    mismatch = cong₂ _-_ (trans (Σ-cong left-marginal) p-sum) (Σ-cong diagonal)
      where
      self : ∀ x → [ x ≟? x ] ≡ 1ℚ
      self x with x ≟ x
      ... | Relation.Nullary.yes _ = refl
      ... | Relation.Nullary.no ne = ⊥-elim (ne refl)
        where open import Data.Empty using (⊥-elim)
      diagonal : ∀ x → C x x ≡ a x
      diagonal x = trans (cong₂ (λ e r → e * a x + r * 1/ d) (self x) (disjoint x))
        (solve 2 (λ a i → con (Data.Integer.Base.+ 1) :* a :+ con (Data.Integer.Base.+ 0) :* i := a) refl (a x) (1/ d))
        where import Data.Integer.Base

  -- d = 0: then p = a = q and the diagonal coupling has no mismatch.
  module Diagonal (p-nonneg : ∀ x → 0ℚ ≤ p x) (q-nonneg : ∀ x → 0ℚ ≤ q x) (d-zero : d ≡ 0ℚ) where
    private
      sum-nonneg : ∀ {k} (g : Fin k → ℚ) → (∀ i → 0ℚ ≤ g i) → 0ℚ ≤ sum g
      sum-nonneg {ℕ.zero} g _ = QP.≤-refl
      sum-nonneg {ℕ.suc k} g h = QP.+-mono-≤ (h Fin.zero) (sum-nonneg (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

      term-le : ∀ {k} (g : Fin k → ℚ) → (∀ i → 0ℚ ≤ g i) → ∀ i → g i ≤ sum g
      term-le {ℕ.suc k} g h Fin.zero = subst (_≤ sum g) (QP.+-identityʳ (g Fin.zero)) (QP.+-monoʳ-≤ (g Fin.zero) (sum-nonneg (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i))))
      term-le {ℕ.suc k} g h (Fin.suc i) = QP.≤-trans (term-le (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)) i)
        (subst (_≤ sum g) (QP.+-identityˡ (sum (λ i → g (Fin.suc i)))) (QP.+-monoˡ-≤ (sum (λ i → g (Fin.suc i))) (h Fin.zero)))

      -- A nonnegative family with zero sum vanishes.
      vanish : ∀ {k} (f : Fin k → ℚ) → (∀ i → 0ℚ ≤ f i) → sum f ≡ 0ℚ → ∀ i → f i ≡ 0ℚ
      vanish f nn s i = QP.≤-antisym (subst (f i ≤_) s (term-le f nn i)) (nn i)

      gap′ : ∀ x → 0ℚ ≤ p x - a x
      gap′ x = gap (QP.p⊓q≤p (p x) (q x))
      gapᵠ : ∀ x → 0ℚ ≤ q x - a x
      gapᵠ x = gap (QP.p⊓q≤q (p x) (q x))

    p≡a : ∀ x → p x ≡ a x
    p≡a x = trans (sym (QP.+-identityʳ (p x))) (trans (cong (p x +_) (sym (QP.+-inverseˡ (a x))))
      (trans (sym (QP.+-assoc (p x) (- a x) (a x))) (trans (cong (_+ a x) (vanish (λ y → p y - a y) gap′ (trans residualᵖ d-zero) x)) (QP.+-identityˡ (a x)))))

    q≡a : ∀ x → q x ≡ a x
    q≡a x = trans (sym (QP.+-identityʳ (q x))) (trans (cong (q x +_) (sym (QP.+-inverseˡ (a x))))
      (trans (sym (QP.+-assoc (q x) (- a x) (a x))) (trans (cong (_+ a x) (vanish (λ y → q y - a y) gapᵠ (trans residual d-zero) x)) (QP.+-identityˡ (a x)))))

    -- So p = q, and the diagonal coupling [x = y]·p(x) has mismatch 0 = d.
    equal : ∀ x → p x ≡ q x
    equal x = trans (p≡a x) (sym (q≡a x))
