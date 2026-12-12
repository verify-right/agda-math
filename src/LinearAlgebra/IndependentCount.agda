{-# OPTIONS --safe --without-K #-}
-- Counting independent families over a finite field.
--
-- F is a field on Fin q. Independence of v₁, …, v_k ∈ F^d is decidable
-- (`independent?`), by recursion: (e, v) is independent iff v is and
-- e ∉ span(v) (`LinearAlgebra.BasisExtension.extend` and its converse
-- `LinearAlgebra.SpanCount.restrict`, `outside`). Counting tuples of
-- tables (`Counting.FiniteVec.vecs`) and splitting off the first vector,
-- each independent k-family has exactly q^d − q^k extensions
-- (`LinearAlgebra.SpanCount.outside-count`), so
--   #{independent k-tuples in F^d} = ∏_{i<k} (q^d − q^i)           (`independent-count`).
-- For k = d these are the ordered bases, |GL_d(F_q)|.
-- Reference: R. Lidl, H. Niederreiter, Finite Fields (1997), §3.2 (order of GL);
-- Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., Proposition 1.7.2.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.IndependentCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _*_; _^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using ()
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; _∷_; lookup)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (¬?; _×?_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Relation.Binary.PropositionalEquality
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row)
open import LinearAlgebra.BasisExtension isField _≟_ inverse nontrivial using (combo; InSpan; Independent; extend)
open import LinearAlgebra.SpanCount isField inverse nontrivial using (in-span-dec; restrict; outside; outside-count)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using () renaming (sum-cong-≋ to Fsum-cong)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Counting.Finite using (Finite; size; to; vectors; count; indicator; does-⇔)
open import Counting.FunctionCount using (countF)
open import Counting.FiniteVec using (vecs; count-cons)

private
  -- Independence respects pointwise equality of families.
  resp : ∀ {k d} {v w : Fin k → Row d} → (∀ i j → v i j ≡ w i j) → Independent v → Independent w
  resp e I c z = I c (λ j → trans (Fsum-cong (λ i → cong (CommutativeRing._*_ Field (c i)) (e i j))) (z j))

  split : ∀ {k d} (v : Fin (suc k) → Row d) i j → cons (v Fin.zero) (tail v) i j ≡ v i j
  split v Fin.zero j = refl
  split v (Fin.suc i) j = refl

independent? : ∀ {k d} (v : Fin k → Row d) → Dec (Independent v)
independent? {zero} v = yes (λ c z ())
independent? {suc k} v with independent? (tail v) | in-span-dec (tail v) (v Fin.zero)
... | no ¬I | _ = no (λ J → ¬I (restrict (v Fin.zero) (tail v) (resp (λ i j → sym (split v i j)) J)))
... | yes I | yes s = no (λ J → outside (v Fin.zero) (tail v) (resp (λ i j → sym (split v i j)) J) s)
... | yes I | no out = yes (resp (split v) (extend (tail v) (v Fin.zero) I out))

module _ (d : ℕ) where

  private
    Vd = vectors q d
    Tuples = λ k → vecs Vd k

  -- The family of rows of a table tuple.
  fam : ∀ {k} → Vec (Vec (Fin q) d) k → Fin k → Row d
  fam T i = lookup (lookup T i)

  I : ℕ → ℕ
  I k = count (Tuples k) (λ T → independent? (fam T))

  -- ∏_{i<k} (q^d − q^i).
  falling : ℕ → ℕ
  falling zero = 1
  falling (suc k) = falling k * (q ^ d ∸ q ^ k)

  private
    -- (x, T) independent iff T independent and x ∉ span T.
    head : ∀ {k} (x : Vec (Fin q) d) (T : Vec (Vec (Fin q) d) k) →
      does (independent? (fam (x ∷ T))) ≡ does (independent? (fam T) ×? ¬? (in-span-dec (fam T) (lookup x)))
    head x T = does-⇔
      (λ J → restrict (lookup x) (fam T) (resp (λ i j → sym (fam-cons i j)) J) , outside (lookup x) (fam T) (resp (λ i j → sym (fam-cons i j)) J))
      (λ (J , out) → resp fam-cons (extend (fam T) (lookup x) J out))
      (independent? (fam (x ∷ T))) (independent? (fam T) ×? ¬? (in-span-dec (fam T) (lookup x)))
      where
      fam-cons : ∀ i j → cons (lookup x) (fam T) i j ≡ fam (x ∷ T) i j
      fam-cons Fin.zero j = refl
      fam-cons (Fin.suc i) j = refl

    ind-∧ : ∀ a b → indicator (a ∧ b) ≡ indicator a * indicator b
    ind-∧ false b = refl
    ind-∧ true b = sym (NP.+-identityʳ (indicator b))

    -- #{x ∉ span v} = q^d − q^k for independent v.
    out-count : ∀ k (v : Fin k → Row d) → Independent v → countF (λ x → ¬? (in-span-dec v x)) ≡ q ^ d ∸ q ^ k
    out-count k v J = trans (sym (NP.m+n∸n≡m (countF (λ x → ¬? (in-span-dec v x))) (q ^ k))) (cong (_∸ q ^ k) (outside-count v J))

    -- [I v]·#out(v) = [I v]·(q^d − q^k).
    weighted : ∀ {k} (v : Fin k → Row d) →
      indicator (does (independent? v)) * countF (λ x → ¬? (in-span-dec v x)) ≡ indicator (does (independent? v)) * (q ^ d ∸ q ^ k)
    weighted v with independent? v
    ... | yes J = cong (1 *_) (out-count _ v J)
    ... | no _ = refl

  independent-count : ∀ k → I k ≡ falling k
  independent-count zero = refl
  independent-count (suc k) = begin
    I (suc k)
      ≡⟨ count-cons Vd k (λ T → independent? (fam T)) ⟩
    sum {size Vd} (λ a → sum {size (Tuples k)} (λ t → indicator (does (independent? (fam (to Vd a ∷ to (Tuples k) t))))))
      ≡⟨ sum-cong-≋ {size Vd} (λ a → sum-cong-≋ {size (Tuples k)} (λ t → trans (cong indicator (head (to Vd a) (to (Tuples k) t)))
           (ind-∧ (does (independent? (fam (to (Tuples k) t)))) _))) ⟩
    sum {size Vd} (λ a → sum {size (Tuples k)} (λ t → J t * O t a))
      ≡⟨ ∑-comm {size Vd} {size (Tuples k)} (λ a t → J t * O t a) ⟩
    sum {size (Tuples k)} (λ t → sum {size Vd} (λ a → J t * O t a))
      ≡⟨ sum-cong-≋ {size (Tuples k)} (λ t → trans (sym (*-distribˡ-sum {size Vd} (J t) (O t))) (weighted (fam (to (Tuples k) t)))) ⟩
    sum {size (Tuples k)} (λ t → J t * (q ^ d ∸ q ^ k))
      ≡⟨ sym (*-distribʳ-sum {size (Tuples k)} (q ^ d ∸ q ^ k) J) ⟩
    I k * (q ^ d ∸ q ^ k)
      ≡⟨ cong (_* (q ^ d ∸ q ^ k)) (independent-count k) ⟩
    falling (suc k) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    J : Fin (size (Tuples k)) → ℕ
    J t = indicator (does (independent? (fam (to (Tuples k) t))))
    O : Fin (size (Tuples k)) → Fin (size Vd) → ℕ
    O t a = indicator (does (¬? (in-span-dec (fam (to (Tuples k) t)) (lookup (to Vd a)))))
