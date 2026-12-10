{-# OPTIONS --safe --without-K #-}
-- Deciding A(ker C) ⊆ im B, and simulating A·w + B·X without the witness.
--
-- Over a finite field F on Fin q, let C be r×d, A be p×d and B be p×m.
-- ker C is spanned by the columns v₁, …, v_k of the kernel matrix N_C
-- (`LinearAlgebra.EncodeLinear.matrix`). Solving B·d = A·v_j for each j
-- (`LinearAlgebra.AffineSolve.decide`) either finds d_j for all j, and
-- then every v ∈ ker C has A·v = B·(Σ_j u_j d_j) with u the coordinates of
-- v; or finds a kernel vector v_j with A·v_j ∉ im B (`included?`).
-- When the inclusion holds and w₀ is a public solution of C·w = c, every
-- witness w with C·w = c gives the view A·w + B·X of a uniform X the same
-- law as the simulator A·w₀ + B·X (`simulate`, via
-- `LinearAlgebra.AffineView.same-law`); `AffineView.converse` shows the
-- condition A(w − w₀) ∈ im B is also necessary.
-- Source: ePrint 2026/2880, Remark 7, Theorems 4–5, Appendix D.5.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ImageInclusion {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution; decide)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (matrix; encode-matrix; dot-dot)
open import LinearAlgebra.AffineView isField using (view; same-law)
open import Counting.Finite using (vectors; count; count-bijection)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; *-comm; *-identityʳ; zeroʳ; +-identityˡ; +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Vec.Base using (Vec; tabulate)
open import Data.Vec.Properties using (tabulate-cong)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; does)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

private
  zeros : ∀ k → sum {k} (λ _ → 0#) ≡ 0#
  zeros zero = refl
  zeros (suc k) = trans (+-identityˡ _) (zeros k)

-- The unit vector δ_k.
unit : ∀ {n} → Fin n → Row n
unit k l = if does (l ≟ k) then 1# else 0#

dot-unit : ∀ {n} (r : Row n) (k : Fin n) → dot r (unit k) ≡ r k
dot-unit {suc n} r Fin.zero = trans (cong₂ _+_ (*-identityʳ _) (trans (sum-cong-≋ {n} (λ l → zeroʳ _)) (zeros n))) (+-identityʳ _)
dot-unit {suc n} r (Fin.suc k) = trans (cong₂ _+_ (zeroʳ _) (dot-unit (λ l → r (Fin.suc l)) k)) (+-identityˡ _)

-- Either every j satisfies P, or some j satisfies Q.
private
  collect : ∀ {n} {P Q : Fin n → Set} → (∀ j → P j ⊎ Q j) → (∀ j → P j) ⊎ Σ (Fin n) Q
  collect {zero} f = inj₁ (λ ())
  collect {suc n} f with f Fin.zero | collect (λ j → f (Fin.suc j))
  ... | inj₂ q | _ = inj₂ (Fin.zero , q)
  ... | inj₁ p | inj₂ (j , q) = inj₂ (Fin.suc j , q)
  ... | inj₁ p | inj₁ ps = inj₁ λ { Fin.zero → p ; (Fin.suc j) → ps j }

-- A·v.
_·_ : ∀ {p d} → Matrix p d → Row d → Row p
(A · v) i = dot (A i) v

-- A(ker C) ⊆ im B, as a statement.
Included : ∀ {r d p m} → Matrix r d → Matrix p d → Matrix p m → Set
Included {m = m} C A B = ∀ v → Kernel C v → Σ (Row m) λ x → Solution B (A · v) x

module _ {r d p m : ℕ} (C : Matrix r d) (A : Matrix p d) (B : Matrix p m) where
  open Solve C using (nullity; e; generate; coordinates; sound; reconstruct)

  -- The j-th column of N_C.
  column : Fin nullity → Row d
  column j k = matrix e k j

  private
    column-kernel : ∀ j → Kernel C (column j)
    column-kernel j i = trans (dot-cong (C i) (λ k → trans (sym (dot-unit (matrix e k) j)) (sym (encode-matrix e (unit j) k)))) (sound (unit j) i)

    -- From solutions d_j of B·d = A·column j, solve B·x = A·v for v ∈ ker C.
    combine : (∀ j → Σ (Row m) λ x → Solution B (A · column j) x) → Included C A B
    combine sol v kv = x , λ i → begin
      dot (B i) x                                              ≡⟨ dot-dot (B i) (λ l j → proj₁ (sol j) l) u ⟩
      dot (λ j → dot (B i) (proj₁ (sol j))) u                  ≡⟨ sum-cong-≋ (λ j → cong (_* u j) (proj₂ (sol j) i)) ⟩
      dot (λ j → dot (A i) (column j)) u                        ≡⟨ sym (dot-dot (A i) (matrix e) u) ⟩
      dot (A i) (λ k → dot (matrix e k) u)                      ≡⟨ dot-cong (A i) (λ k → trans (sym (encode-matrix e u k)) (reconstruct v kv k)) ⟩
      dot (A i) v ∎
      where
      open Relation.Binary.PropositionalEquality.≡-Reasoning
      u = coordinates v
      x : Row m
      x l = dot (λ j → proj₁ (sol j) l) u

  included? : Included C A B ⊎ Σ (Row d) λ v → Kernel C v × (∀ x → ¬ Solution B (A · v) x)
  included? with collect (λ j → decide B (A · column j))
  ... | inj₁ sol = inj₁ (combine sol)
  ... | inj₂ (j , none) = inj₂ (column j , column-kernel j , none)

  -- The simulator A·w₀ + B·X has the law of A·w + B·X for every witness w.
  module Simulator (inc : Included C A B) (c : Row r) (w₀ : Row d) (s₀ : Solution C c w₀) where

    private
      dot-sub : ∀ {n} (a x y : Row n) → dot a (λ k → x k + - y k) ≡ dot a x + - dot a y
      dot-sub {n} a x y = trans (sum-cong-≋ {n} (λ k → solve 3 (λ a x y → a :* (x :+ :- y) := a :* x :+ con (Data.Integer.Base.-[1+ 0 ]) :* (a :* y)) refl (a k) (x k) (y k)))
        (trans (∑-distrib-+ {n} _ _) (cong (dot a x +_) (trans (sym (*-distribˡ-sum {n} _ (λ k → a k * y k)))
          (solve 1 (λ t → con (Data.Integer.Base.-[1+ 0 ]) :* t := :- t) refl (dot a y)))))
        where import Data.Integer.Base

    simulate : ∀ (w : Row d) → Solution C c w → ∀ {t} {T : Pred (Vec (Fin q) p) t} (T? : Decidable T) →
      count (vectors q m) (λ x → T? (view (A · w₀) B x)) ≡ count (vectors q m) (λ x → T? (view (A · w) B x))
    simulate w s T? = trans (same-law B (A · w₀) δ T?)
      (count-bijection (vectors q m) (λ x → T? (view (λ i → (A · w₀) i + dot (B i) δ) B x)) (λ x → T? (view (A · w) B x))
        (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
        (λ x → cong (λ v → does (T? v)) (tabulate-cong (λ i → cong (_+ _) (shift i)))))
      where
      diff : Row d
      diff k = w k + - w₀ k
      diff-kernel : Kernel C diff
      diff-kernel i = trans (dot-sub (C i) w w₀) (trans (cong₂ (λ a b → a + - b) (s i) (s₀ i)) (CommutativeRing.-‿inverseʳ Field (c i)))
      δ : Row m
      δ = proj₁ (inc diff diff-kernel)
      shift : ∀ i → (A · w₀) i + dot (B i) δ ≡ (A · w) i
      shift i = trans (cong ((A · w₀) i +_) (trans (proj₂ (inc diff diff-kernel) i) (dot-sub (A i) w w₀)))
        (solve 2 (λ a b → a :+ (b :+ :- a) := b) refl ((A · w₀) i) ((A · w) i))
