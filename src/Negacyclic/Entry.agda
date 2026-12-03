{-# OPTIONS --safe --without-K #-}
-- Entries of the negacyclic multiplication matrix, its transpose and trace.
-- For i, j < n:  matrix b i j = b_(i-j)        if j ≤ i,
--                matrix b i j = -b_(n+i-j)     if i < j.
-- Hence (matrix b)ᵀ = matrix (conjugate b), where conjugate is the
-- substitution X ↦ X⁻¹ = -X^(n-1), and trace (matrix b) = n·b₀.
open import Algebra.Bundles using (CommutativeRing)
module Negacyclic.Entry {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<ᵇ_; _≤_; _<_; s≤s; z≤n)
  renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (true; false)
import Data.Bool.Properties as B
open import Data.Fin.Base as F using (Fin; toℕ; fromℕ<; opposite)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (Equivalence)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as E
open import Negacyclic.Matrix R nf nf-correct using (entry; matrix)
open import Negacyclic.Faithful R nf nf-correct using (at-lookup)
open import Negacyclic.Involution R using (conjugate)
open import Polynomial.Negacyclic R nf nf-correct using (at)
import Algebra.Properties.AbelianGroup +-abelianGroup as Group
import Algebra.Properties.Monoid.Sum +-monoid as Sum
open import Algebra.Definitions.RawMonoid +-rawMonoid using (_×_)

private
  ≡⇒≈ : ∀ {x y} → x E.≡ y → x ≈ y
  ≡⇒≈ E.refl = refl

  true-if : ∀ {m n} → m < n → (m <ᵇ n) E.≡ true
  true-if p = Equivalence.to B.T-≡ (N.<⇒<ᵇ p)

  false-if : ∀ {m n} → ¬ m < n → (m <ᵇ n) E.≡ false
  false-if {m} {n} p = Equivalence.to B.¬T-≡ (λ t → p (N.<ᵇ⇒< m n t))

  minus-zero : ∀ x → x + (- 0#) ≈ x
  minus-zero x = trans (+-cong refl Group.ε⁻¹≈ε) (+-identityʳ x)

-- The three cases of the guard in `entry`.
module _ {n} (b : Vec Carrier n) where

  entry-in : ∀ k (j : Fin n) → toℕ j ≤ k → k ∸ toℕ j < n → entry b k j E.≡ at b (k ∸ toℕ j)
  entry-in k j p q rewrite true-if {toℕ j} {suc k} (s≤s p) | true-if q = E.refl

  entry-below : ∀ k (j : Fin n) → k < toℕ j → entry b k j E.≡ 0#
  entry-below k j p rewrite false-if {toℕ j} {suc k} (λ s → N.<⇒≱ p (ℕ.s≤s⁻¹ s)) = E.refl

  entry-above : ∀ k (j : Fin n) → n ≤ k ∸ toℕ j → entry b k j E.≡ 0#
  entry-above k j p with toℕ j <ᵇ suc k
  ... | false = E.refl
  ... | true rewrite false-if {k ∸ toℕ j} {n} (λ s → N.<⇒≱ s p) = E.refl

  -- j ≤ i: the entry is b_(i-j).
  lower : ∀ (i j : Fin n) → toℕ j ≤ toℕ i → matrix b i j ≈ at b (toℕ i ∸ toℕ j)
  lower i j p =
    trans (+-cong (≡⇒≈ (entry-in (toℕ i) j p (N.≤-<-trans (N.m∸n≤m (toℕ i) (toℕ j)) (FP.toℕ<n i))))
                  (-‿cong (≡⇒≈ (entry-above (toℕ i +ℕ n) j wrap))))
      (minus-zero _)
    where
    wrap : n ≤ (toℕ i +ℕ n) ∸ toℕ j
    wrap = E.subst (n ≤_) (E.sym (N.+-∸-comm n p)) (N.m≤n+m n (toℕ i ∸ toℕ j))

  -- i < j: the entry is -b_(n+i-j).
  upper : ∀ (i j : Fin n) → toℕ i < toℕ j → matrix b i j ≈ - at b ((toℕ i +ℕ n) ∸ toℕ j)
  upper i j p =
    trans (+-cong (≡⇒≈ (entry-below (toℕ i) j p))
                  (-‿cong (≡⇒≈ (entry-in (toℕ i +ℕ n) j reach fold))))
      (+-identityˡ _)
    where
    j≤n = N.<⇒≤ (FP.toℕ<n j)
    reach : toℕ j ≤ toℕ i +ℕ n
    reach = N.≤-trans j≤n (N.m≤n+m n (toℕ i))
    fold : (toℕ i +ℕ n) ∸ toℕ j < n
    fold = E.subst (_< n) (E.sym (N.+-∸-assoc (toℕ i) j≤n))
      (E.subst (toℕ i +ℕ (n ∸ toℕ j) <_) (N.m+[n∸m]≡n j≤n) (N.+-monoˡ-< (n ∸ toℕ j) p))

  diagonal : ∀ (i : Fin n) → matrix b i i ≈ at b 0
  diagonal i = trans (lower i i N.≤-refl) (≡⇒≈ (E.cong (at b) (N.n∸n≡0 (toℕ i))))

-- trace (matrix b) = n·b₀.
trace : ∀ {n} → (Fin n → Fin n → Carrier) → Carrier
trace M = Sum.sum (λ i → M i i)

trace-matrix : ∀ {n} (b : Vec Carrier n) → trace (matrix b) ≈ n × at b 0
trace-matrix {n} b = trans (Sum.sum-cong-≋ (diagonal b)) (Sum.sum-replicate n)

-- Coefficients of the conjugate, read by `at`.
private
  at-tabulate : ∀ {m} (f : Fin m → Carrier) k (p : k < m) → at (tabulate f) k E.≡ f (fromℕ< p)
  at-tabulate {suc m} f zero p = E.refl
  at-tabulate {suc m} f (suc k) p = at-tabulate (λ i → f (F.suc i)) k (ℕ.s<s⁻¹ p)

  pred-sub : ∀ {m k} → k < m → m ∸ k E.≡ suc (m ∸ suc k)
  pred-sub {suc m} {k} p = N.∸-suc (ℕ.s≤s⁻¹ p)

at-conjugate-zero : ∀ {m} (b : Vec Carrier (suc m)) → at (conjugate b) 0 E.≡ at b 0
at-conjugate-zero (x ∷ xs) = E.refl

-- For 0 < K < n, the coefficient K of the conjugate is -b_(n-K).
at-conjugate : ∀ {m} (b : Vec Carrier (suc m)) k → k < m →
  at (conjugate b) (suc k) ≈ - at b (suc m ∸ suc k)
at-conjugate {m} (x ∷ xs) k p = ≡⇒≈ (E.trans (at-tabulate _ k p)
  (E.cong -_ (E.sym (E.trans (E.cong (at (x ∷ xs)) (pred-sub p))
    (E.trans (E.cong (at xs) (E.sym (E.trans (FP.opposite-prop (fromℕ< p))
      (E.cong (λ t → m ∸ suc t) (FP.toℕ-fromℕ< p)))))
      (at-lookup xs (opposite (fromℕ< p))))))))

private
  case-lt : ∀ {m} (b : Vec Carrier (suc m)) (i j : Fin (suc m)) → toℕ j < toℕ i →
    matrix (conjugate b) i j ≈ matrix b j i
  case-lt {m} b i j j<i with N.m≤n⇒∃[o]m+o≡n j<i
  ... | d , e = trans (lower (conjugate b) i j (N.<⇒≤ j<i))
        (trans (≡⇒≈ (E.cong (at (conjugate b)) sub))
          (trans (at-conjugate b d bound)
            (sym (trans (upper b j i j<i) (-‿cong (≡⇒≈ (E.cong (at b) wrap)))))))
    where
    sub : toℕ i ∸ toℕ j E.≡ suc d
    sub = E.trans (E.cong (_∸ toℕ j) (E.trans (E.sym e) (E.sym (N.+-suc (toℕ j) d)))) (N.m+n∸m≡n (toℕ j) (suc d))
    bound : d < m
    bound = ℕ.s≤s⁻¹ (N.≤-<-trans (N.m≤m+n (suc d) (toℕ j))
      (E.subst (_< suc m) (E.trans (E.sym e) (E.cong suc (N.+-comm (toℕ j) d)) ) (FP.toℕ<n i)))
    wrap : (toℕ j +ℕ suc m) ∸ toℕ i E.≡ suc m ∸ suc d
    wrap = E.trans (E.cong ((toℕ j +ℕ suc m) ∸_) (E.trans (E.sym e) (E.sym (N.+-suc (toℕ j) d))))
      (N.[m+n]∸[m+o]≡n∸o (toℕ j) (suc m) (suc d))
  case-gt : ∀ {m} (b : Vec Carrier (suc m)) (i j : Fin (suc m)) → toℕ i < toℕ j →
    matrix (conjugate b) i j ≈ matrix b j i
  case-gt {m} b i j i<j with N.m≤n⇒∃[o]m+o≡n i<j
  ... | d , e = trans (upper (conjugate b) i j i<j)
        (trans (-‿cong (trans (≡⇒≈ (E.cong (at (conjugate b)) wrap)) (at-conjugate b (m ∸ suc d) bound)))
          (trans (Group.⁻¹-involutive _)
            (sym (trans (lower b j i (N.<⇒≤ i<j)) (≡⇒≈ (E.cong (at b) (E.trans sub (E.sym back))))))))
    where
    sub : toℕ j ∸ toℕ i E.≡ suc d
    sub = E.trans (E.cong (_∸ toℕ i) (E.trans (E.sym e) (E.sym (N.+-suc (toℕ i) d)))) (N.m+n∸m≡n (toℕ i) (suc d))
    d<m : d < m
    d<m = ℕ.s≤s⁻¹ (N.≤-<-trans (N.m≤m+n (suc d) (toℕ i))
      (E.subst (_< suc m) (E.trans (E.sym e) (E.cong suc (N.+-comm (toℕ i) d))) (FP.toℕ<n j)))
    bound : m ∸ suc d < m
    bound = N.∸-monoʳ-< (s≤s z≤n) d<m
    wrap : (toℕ i +ℕ suc m) ∸ toℕ j E.≡ suc (m ∸ suc d)
    wrap = E.trans (E.cong ((toℕ i +ℕ suc m) ∸_) (E.trans (E.sym e) (E.sym (N.+-suc (toℕ i) d))))
      (E.trans (N.[m+n]∸[m+o]≡n∸o (toℕ i) (suc m) (suc d)) (pred-sub d<m))
    back : suc m ∸ suc (m ∸ suc d) E.≡ suc d
    back = E.trans (E.cong (λ t → suc m ∸ t) (E.sym (pred-sub d<m))) (N.m∸[m∸n]≡n (N.<⇒≤ (s≤s d<m)))
  zero-sub : ∀ {x y} → x E.≡ y → x ∸ y E.≡ 0
  zero-sub {x} E.refl = N.n∸n≡0 x

-- The transpose of matrix b is the matrix of the conjugate.
transpose-conjugate : ∀ {n} (b : Vec Carrier n) (i j : Fin n) → matrix (conjugate b) i j ≈ matrix b j i
transpose-conjugate {suc m} b i j with N.<-cmp (toℕ j) (toℕ i)
... | tri< j<i _ _ = case-lt b i j j<i
... | tri> _ _ i<j = case-gt b i j i<j
... | tri≈ _ j≡i _ = trans (lower (conjugate b) i j (N.≤-reflexive j≡i))
  (trans (≡⇒≈ (E.trans (E.cong (at (conjugate b)) (zero-sub (E.sym j≡i))) (at-conjugate-zero b)))
    (sym (trans (lower b j i (N.≤-reflexive (E.sym j≡i))) (≡⇒≈ (E.cong (at b) (zero-sub j≡i))))))
