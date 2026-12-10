{-# OPTIONS --safe --without-K #-}
-- Deciding A·x = b and parametrizing its solutions.
--
-- Eliminate the augmented matrix [A | −b] with the unknown t last. If the
-- last column of the echelon shape is free, the kernel has a vector with
-- t = 1, and its first n coordinates solve A·x = b (`decide`, inj₁). If it
-- is a pivot, t is determined by no later coordinates, so every kernel
-- vector has t = 0; a solution x would give the kernel vector (x, 1), so
-- none exists (`decide`, inj₂; needs 1 ≠ 0).
-- For a solution x₀ the solutions are x₀ + N_A u for u ∈ F^nullity, with
-- inverse x ↦ coordinates (x − x₀) (`fibre`), so the fibre has
-- q^(n − rank A) elements over a field of size q.
-- Source: ePrint 2025/1085, Section 4.1, Theorem 4; ePrint 2026/2880,
--   Section 5.1, Lemma 1 (constructive extension of the kernel theorem).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃)
module LinearAlgebra.AffineSolve {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import LinearAlgebra.Elimination isField _≟_ inverse
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; *-identityʳ; zeroʳ; +-identityʳ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Vec.Functional using (tail; _++_) renaming (_∷_ to cons)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

-- The last coordinate of a row of length n + 1.
last : ∀ n → Fin (n ℕ.+ 1)
last n = n ↑ʳ Fin.zero

-- Either a fitting vector with last coordinate 1, or all fitting vectors
-- have last coordinate 0.
last-column : ∀ n (e : Echelon (n ℕ.+ 1)) →
  (Σ (Row (n ℕ.+ 1)) λ y → Fits e y × y (last n) ≡ 1#) ⊎ (∀ y → Fits e y → y (last n) ≡ 0#)
last-column zero (free end) = inj₁ ((λ _ → 1#) , tt , refl)
last-column zero (pivot r end) = inj₂ (λ y fit → proj₁ fit)
last-column (suc n) (free e) with last-column n e
... | inj₁ (y , fit , one) = inj₁ (cons 0# y , fit , one)
... | inj₂ none = inj₂ (λ y fit → none (tail y) fit)
last-column (suc n) (pivot r e) with last-column n e
... | inj₁ (y , fit , one) = inj₁ (cons (dot r y) y , (refl , fit) , one)
... | inj₂ none = inj₂ (λ y fit → none (tail y) (proj₂ fit))

Solution : ∀ {m n} → Matrix m n → Row m → Row n → Set
Solution M b x = ∀ i → dot (M i) x ≡ b i

module _ {m n : ℕ} (M : Matrix m n) (b : Row m) where

  augmented : Matrix m (n ℕ.+ 1)
  augmented i = M i ++ (λ _ → - b i)

  private
    open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
    open import Algebra.GramProduct (CommutativeRing.commutativeSemiring Field) using (sum-↑)
    open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_; con)

    front : ∀ {k} (u : Row n) (v : Row k) j → (u ++ v) (j ↑ˡ k) ≡ u j
    front {k} u v j = cong Data.Sum.Base.[ u , v ] (splitAt-↑ˡ n j k)
      where import Data.Sum.Base

    -- dot ([M_i | −b_i]) y = M_i·(front of y) − b_i·(last of y).
    split-dot : ∀ i (y : Row (n ℕ.+ 1)) → dot (augmented i) y ≡ dot (M i) (λ k → y (k ↑ˡ 1)) + (- b i * y (last n) + 0#)
    split-dot i y = trans (sum-↑ n 1 (λ j → augmented i j * y j))
      (cong₂ _+_ (sum-cong-≋ {n} (λ k → cong (_* y (k ↑ˡ 1)) (front (M i) (λ _ → - b i) k)))
                 (cong (λ z → z * y (last n) + 0#) (cong Data.Sum.Base.[ M i , (λ _ → - b i) ] (splitAt-↑ʳ n 1 Fin.zero))))
      where import Data.Sum.Base
            open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)

  from-kernel : ∀ y → Kernel augmented y → y (last n) ≡ 1# → Solution M b (λ k → y (k ↑ˡ 1))
  from-kernel y k one i = trans (sym (solve 2 (λ d c → (d :+ (:- c :* con (Data.Integer.Base.+ 1) :+ con (Data.Integer.Base.+ 0))) :+ c := d) refl (dot (M i) _) (b i)))
    (trans (cong (λ z → z + b i) (trans (cong (λ t → dot (M i) (λ k → y (k ↑ˡ 1)) + (- b i * t + 0#)) (sym one)) (trans (sym (split-dot i y)) (k i))))
      (solve 1 (λ c → con (Data.Integer.Base.+ 0) :+ c := c) refl (b i)))
    where import Data.Integer.Base

  to-kernel : ∀ x → Solution M b x → Kernel augmented (x ++ λ _ → 1#)
  to-kernel x s i = trans (split-dot i (x ++ λ _ → 1#))
    (trans (cong₂ (λ d t → d + (- b i * t + 0#)) (trans (dot-cong (M i) (front x (λ _ → 1#))) (s i)) (cong Data.Sum.Base.[ x , (λ _ → 1#) ] (Data.Fin.Properties.splitAt-↑ʳ n 1 Fin.zero)))
      (solve 1 (λ c → c :+ (:- c :* con (Data.Integer.Base.+ 1) :+ con (Data.Integer.Base.+ 0)) := con (Data.Integer.Base.+ 0)) refl (b i)))
    where import Data.Integer.Base
          import Data.Sum.Base
          import Data.Fin.Properties

  -- A solution, or a proof that there is none.
  decide : (Σ (Row n) (Solution M b)) ⊎ (∀ x → ¬ Solution M b x)
  decide with last-column n (Solve.e augmented)
  ... | inj₁ (y , fit , one) = inj₁ ((λ k → y (k ↑ˡ 1)) , from-kernel y (backward (Solve.reduction augmented) y fit) one)
  ... | inj₂ none = inj₂ (λ x s → nontrivial (trans (sym (cong Data.Sum.Base.[ x , (λ _ → 1#) ] (Data.Fin.Properties.splitAt-↑ʳ n 1 Fin.zero)))
          (none (x ++ λ _ → 1#) (forward (Solve.reduction augmented) _ (to-kernel x s)))))
    where import Data.Sum.Base
          import Data.Fin.Properties

  -- Solutions are x₀ + N_A u.
  module Fibre (x₀ : Row n) (s₀ : Solution M b x₀) where
    open Solve M using (nullity; generate; coordinates; sound; reconstruct; unique; e)

    private
      dot-+ : ∀ (r x y : Row n) → dot r (λ k → x k + y k) ≡ dot r x + dot r y
      dot-+ r x y = trans (dot-comm r _) (trans (dot-add x y r) (cong₂ _+_ (dot-comm x r) (dot-comm y r)))
        where
        dot-comm : ∀ (u v : Row n) → dot u v ≡ dot v u
        dot-comm u v = Algebra.Properties.CommutativeMonoid.Sum.sum-cong-≋ (CommutativeRing.+-commutativeMonoid Field) {n} (λ k → CommutativeRing.*-comm Field (u k) (v k))
          where import Algebra.Properties.CommutativeMonoid.Sum

      project-cong : ∀ {k} (ε : Echelon k) {x y : Row k} → x ≐ y → project ε x ≐ project ε y
      project-cong end eq ()
      project-cong (free ε) eq Fin.zero = eq Fin.zero
      project-cong (free ε) eq (Fin.suc i) = project-cong ε (λ j → eq (Fin.suc j)) i
      project-cong (pivot r ε) eq i = project-cong ε (λ j → eq (Fin.suc j)) i

    to : Row nullity → Row n
    to u k = x₀ k + generate u k

    to-solution : ∀ u → Solution M b (to u)
    to-solution u i = trans (dot-+ (M i) x₀ (generate u)) (trans (cong₂ _+_ (s₀ i) (sound u i)) (+-identityʳ (b i)))

    from : Row n → Row nullity
    from x = coordinates (λ k → x k + - x₀ k)

    from-to : ∀ u → from (to u) ≐ u
    from-to u i = trans (project-cong e (λ k → solve 2 (λ x g → x :+ g :+ :- x := g) refl (x₀ k) (generate u k)) i) (unique u i)

    to-from : ∀ x → Solution M b x → to (from x) ≐ x
    to-from x s k = trans (cong (x₀ k +_) (reconstruct _ difference k)) (solve 2 (λ a y → a :+ (y :+ :- a) := y) refl (x₀ k) (x k))
      where
      difference : Kernel M (λ k → x k + - x₀ k)
      difference i = trans (dot-+ (M i) x (λ k → - x₀ k)) (trans (cong (dot (M i) x +_) (dot-neg (M i) x₀)) (trans (cong₂ (λ u v → u + - v) (s i) (s₀ i)) (CommutativeRing.-‿inverseʳ Field (b i))))
        where
        dot-neg : ∀ (r y : Row n) → dot r (λ k → - y k) ≡ - dot r y
        dot-neg r y = trans (Algebra.Properties.CommutativeMonoid.Sum.sum-cong-≋ (CommutativeRing.+-commutativeMonoid Field) {n} (λ k → solve 2 (λ a c → a :* (:- c) := :- con (Data.Integer.Base.+ 1) :* (a :* c)) refl (r k) (y k)))
          (trans (sym (Algebra.Properties.Semiring.Sum.*-distribˡ-sum (CommutativeRing.semiring Field) {n} (- 1#) (λ k → r k * y k))) (solve 1 (λ t → :- con (Data.Integer.Base.+ 1) :* t := :- t) refl (dot r y)))
          where import Algebra.Properties.CommutativeMonoid.Sum
                import Algebra.Properties.Semiring.Sum
                import Data.Integer.Base
