{-# OPTIONS --safe --without-K #-}
-- Laws of affine views of a uniform vector.
--
-- Let X be uniform on F^m for a field F on Fin q, and B a p×m matrix. The
-- view o + B·X has the same law as o′ + B·X whenever o′ − o ∈ im B: if
-- o′ = o + B·d, the translation x ↦ x − d of F^m carries one count to the
-- other (`same-law`). For views Y_w = A·w + B·X of witnesses w this gives
-- equal laws when A(w′ − w) = B·d; whether A(ker C) ⊆ im B can be checked
-- on a kernel basis with `LinearAlgebra.AffineSolve.decide`. Conversely,
-- equal laws force o′ − o ∈ im B (`converse`).
-- Source: ePrint 2026/2880, Remark 7, Theorems 4–5, Appendix D.5;
--   ePrint 2025/1085, Theorem 4 (the
--   joint-image criterion and its converse).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
module LinearAlgebra.AffineView {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Algebra.Bundles using (CommutativeRing)
private
  F : CommutativeRing _ _
  F = record { isCommutativeRing = isRing }
open CommutativeRing F using (_+_; _*_; -_; 0#)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; _≢_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid F) using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring F) using (*-distribˡ-sum)
open import Counting.Finite using (vectors; count; count-bijection)
open import Matrix.Ring (CommutativeRing.ring F) using (sum-neg)
open import Ring.IntegerSolver F using (solve; _:=_; _:+_; _:*_; :-_)

Row : ℕ → Set
Row n = Fin n → Fin q

-- B·x for x given as a vector.
apply : ∀ {p m} → (Fin p → Row m) → Vec (Fin q) m → Row p
apply B x i = sum (λ j → B i j * lookup x j)

private
  shift : ∀ {m} → Row m → Vec (Fin q) m → Vec (Fin q) m
  shift d x = tabulate (λ j → lookup x j + d j)

  shift-shift : ∀ {m} (d : Row m) x → shift (λ j → - d j) (shift d x) ≡ x
  shift-shift d x = trans (tabulate-cong (λ j → trans (cong (_+ - d j) (lookup∘tabulate (λ k → lookup x k + d k) j)) (solve 2 (λ a b → a :+ b :+ :- b := a) refl (lookup x j) (d j)))) (tabulate∘lookup x)

  shift-shift′ : ∀ {m} (d : Row m) x → shift d (shift (λ j → - d j) x) ≡ x
  shift-shift′ d x = trans (tabulate-cong (λ j → trans (cong (_+ d j) (lookup∘tabulate (λ k → lookup x k + - d k) j)) (solve 2 (λ a b → a :+ :- b :+ b := a) refl (lookup x j) (d j)))) (tabulate∘lookup x)

  -- B(x − d) = Bx − Bd.
  apply-shift : ∀ {p m} (B : Fin p → Row m) (d : Row m) (x : Vec (Fin q) m) (i : Fin p) → apply B (shift (λ j → - d j) x) i ≡ apply B x i + - sum (λ j → B i j * d j)
  apply-shift {m = m} B d x i = trans (sum-cong-≋ {m} {λ j → B i j * lookup (shift (λ j → - d j) x) j} {λ j → B i j * lookup x j + - (B i j * d j)} (λ j → trans (cong (B i j *_) (lookup∘tabulate (λ k → lookup x k + - d k) j)) (solve 3 (λ b x d → b :* (x :+ :- d) := b :* x :+ :- (b :* d)) refl (B i j) (lookup x j) (d j))))
    (trans (∑-distrib-+ (λ j → B i j * lookup x j) (λ j → - (B i j * d j))) (cong (apply B x i +_) (sum-neg {m} (λ j → B i j * d j))))

-- The view o + B·x as a vector.
view : ∀ {p m} → Row p → (Fin p → Row m) → Vec (Fin q) m → Vec (Fin q) p
view o B x = tabulate (λ i → o i + apply B x i)

-- If o′ = o + B·d, then o + B·X and o′ + B·X have the same law: every
-- decidable event T on F^p has the same number of solutions x ∈ F^m.
same-law : ∀ {p m} (B : Fin p → Row m) (o : Row p) (d : Row m) {t} {T : Pred (Vec (Fin q) p) t} (T? : Decidable T) →
  count (vectors q m) (λ x → T? (view o B x)) ≡ count (vectors q m) (λ x → T? (view (λ i → o i + sum (λ j → B i j * d j)) B x))
same-law {p} {m} B o d T? = count-bijection (vectors q m) (λ x → T? (view o B x)) (λ x → T? (view o′ B x))
  (shift (λ j → - d j)) (shift d) (shift-shift d) (shift-shift′ d)
  (λ x → cong (λ v → does (T? v)) (tabulate-cong (λ i → sym (trans (cong (o′ i +_) (apply-shift B d x i))
    (solve 3 (λ a e b → a :+ e :+ (b :+ :- e) := a :+ b) refl (o i) (sum (λ j → B i j * d j)) (apply B x i))))))
  where o′ = λ i → o i + sum (λ j → B i j * d j)

-- Every reachable output has as many preimages as 0: the pushforward of
-- the uniform law by x ↦ B·x is uniform on im B, each point with
-- |ker B| = q^(m − rank B) preimages (`fibre-size`: the views −B·d + B·x
-- and 0 + B·x hit 0 equally often).
fibre-size : ∀ {p m} (B : Fin p → Row m) (d : Row m) {t} {T : Pred (Vec (Fin q) p) t} (T? : Decidable T) →
  count (vectors q m) (λ x → T? (view (λ i → - sum (λ j → B i j * d j)) B x)) ≡ count (vectors q m) (λ x → T? (view (λ _ → 0#) B x))
fibre-size {p} {m} B d T? = trans (same-law B (λ i → - sum (λ j → B i j * d j)) d T?)
  (count-bijection (vectors q m) (λ x → T? (view o′ B x)) (λ x → T? (view (λ _ → 0#) B x)) (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
    (λ x → cong (λ v → does (T? v)) (tabulate-cong (λ i → cong (_+ apply B x i) (CommutativeRing.-‿inverseˡ F (sum (λ j → B i j * d j)))))))
  where o′ = λ i → - sum (λ j → B i j * d j) + sum (λ j → B i j * d j)

------------------------------------------------------------------------
-- The converse: equal laws force o′ − o ∈ im B

open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Fin.Properties using (any?)
open import Relation.Nullary using (yes; no)
open import Counting.Finite using (Finite; indicator)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (false)
import Data.Nat.Properties
import Data.Nat.Base as ℕ
import Data.Fin.Base as Fin
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid using () renaming (sum to Σℕ)

private
  -- A positive count has a witness.
  witness : ∀ {n} (E : Finite (Vec (Fin q) n)) {t} {T : Pred (Vec (Fin q) n) t} (T? : Decidable T) →
    count E T? ≢ 0 → Σ (Vec (Fin q) n) T
  witness E T? pos with any? (λ i → T? (Finite.to E i))
  ... | yes (i , t) = Finite.to E i , t
  ... | no none = ⊥-elim (pos (zeros (λ i → none′ i)))
    where
    open import Relation.Nullary using (does)
    none′ : ∀ i → does (T? (Finite.to E i)) ≡ false
    none′ i with T? (Finite.to E i)
    ... | yes t = ⊥-elim (none (i , t))
    ... | no _ = refl
    zeros : (∀ i → does (T? (Finite.to E i)) ≡ false) → count E T? ≡ 0
    zeros h = trans (Algebra.Properties.CommutativeMonoid.Sum.sum-cong-≋ Data.Nat.Properties.+-0-commutativeMonoid {Finite.size E} {λ i → indicator (does (T? (Finite.to E i)))} {λ _ → 0} (λ i → cong indicator (h i)))
      (Algebra.Properties.CommutativeMonoid.Sum.sum-replicate-zero Data.Nat.Properties.+-0-commutativeMonoid (Finite.size E))
      where import Algebra.Properties.CommutativeMonoid.Sum
            import Data.Nat.Properties

  -- A witness makes the count positive.
  positive : ∀ {n} (E : Finite (Vec (Fin q) n)) {t} {T : Pred (Vec (Fin q) n) t} (T? : Decidable T) →
    ∀ x → T x → count E T? ≢ 0
  positive E {T = T} T? x t zero-count = Data.Nat.Properties.<⇒≱ (ℕ.s≤s ℕ.z≤n) (subst₀ zero-count (subst₁ hit (term-le (λ i → indicator (does (T? (Finite.to E i)))) (Finite.from E x))))
    where
    term-le : ∀ {k} (f : Fin k → ℕ) i → f i ℕ.≤ Σℕ f
    term-le {ℕ.suc k} f Fin.zero = Data.Nat.Properties.m≤m+n (f Fin.zero) _
    term-le {ℕ.suc k} f (Fin.suc i) = Data.Nat.Properties.≤-trans (term-le (λ j → f (Fin.suc j)) i) (Data.Nat.Properties.m≤n+m _ (f Fin.zero))
    hit : indicator (does (T? (Finite.to E (Finite.from E x)))) ≡ 1
    hit with T? (Finite.to E (Finite.from E x))
    ... | yes _ = refl
    ... | no ¬t = ⊥-elim (¬t (subst′ (Finite.strictlyInverseˡ E x) t))
      where subst′ : ∀ {a b} → a ≡ b → T b → T a
            subst′ refl t = t
    subst₁ : ∀ {a b c} → a ≡ b → a ℕ.≤ c → b ℕ.≤ c
    subst₁ refl h = h
    subst₀ : ∀ {a b c} → b ≡ c → a ℕ.≤ b → a ℕ.≤ c
    subst₀ refl h = h

-- If o + B·X and o′ + B·X have the same law, then o′ = o + B·x for some x
-- (`converse`): o′ is hit by the second view (x = 0), so also by the first.
converse : ∀ {p m} (B : Fin p → Row m) (o o′ : Row p) →
  (∀ {t} {T : Pred (Vec (Fin q) p) t} (T? : Decidable T) →
    count (vectors q m) (λ x → T? (view o B x)) ≡ count (vectors q m) (λ x → T? (view o′ B x))) →
  Σ (Vec (Fin q) m) λ x → ∀ i → o′ i ≡ o i + apply B x i
converse {p} {m} B o o′ same with witness (vectors q m) (λ x → hits (view o B x))
  (λ zero-count → positive (vectors q m) (λ x → hits (view o′ B x)) (replicate m 0#) origin (trans (sym (same hits)) zero-count))
  where
  open import Data.Vec.Base using (replicate)
  open import Data.Vec.Properties using (≡-dec; lookup-replicate)
  open import Data.Fin.Properties using (_≟_)
  hits : ∀ v → Relation.Nullary.Dec (v ≡ tabulate o′)
  hits v = ≡-dec _≟_ v (tabulate o′)
  origin : view o′ B (replicate m 0#) ≡ tabulate o′
  origin = tabulate-cong (λ i → trans (cong (o′ i +_) (trans (sum-cong-≋ (λ j → trans (cong (B i j *_) (lookup-replicate j 0#)) (CommutativeRing.zeroʳ F (B i j)))) (zeros m))) (CommutativeRing.+-identityʳ F (o′ i)))
    where
    zeros : ∀ k → sum {k} (λ _ → 0#) ≡ 0#
    zeros ℕ.zero = refl
    zeros (ℕ.suc k) = trans (CommutativeRing.+-identityˡ F _) (zeros k)
... | x , e = x , λ i → trans (sym (trans (cong (λ v → lookup v i) e) (lookup∘tabulate o′ i))) (lookup∘tabulate (λ i → o i + apply B x i) i)
