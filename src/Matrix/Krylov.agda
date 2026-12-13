{-# OPTIONS --safe --without-K #-}
-- The minimal annihilating polynomial of a vector under a matrix.
--
-- For A : n × n and v ∈ Fⁿ over a finite field, p(A)v is the Horner
-- action `apply p v` (c₀v + A(c₁v + A(…))). The Krylov vectors are
-- kry k = Aᵏv. Then:
-- * `annihilator-exists`: n + 1 vectors of Fⁿ are dependent
--   (`LinearAlgebra.WideKernel`), so some nonzero q with deg q ≤ n has
--   q(A)v = 0; dividing by the leading coefficient gives a monic one.
-- * `krylov`: the least L with A^L v in the span of v, …, A^(L−1)v, found
--   by `LinearAlgebra.AffineSolve.decide`; L ≤ n, p = X^L + Σ xⱼXʲ.
-- * `minimal`: no nonzero polynomial below degree L annihilates v;
--   `independent`: v, …, A^(L−1)v are independent;
--   `divides`: every annihilator is a multiple of p; `unique`: p is the only
--   monic annihilator of degree L; `span-contains`: every Aᵏv lies in the
--   span of v, …, A^(L−1)v, so the span is invariant under A.
-- For v = 0 (and n = 0) the result is L = 0, p = 1.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
--   University Press, 2013, Section 3.3 (minimal polynomial of a vector,
--   Krylov subspaces).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Matrix.Krylov {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {n : ℕ} (A : Fin n → Fin n → Fin q) (v : Fin n → Fin q)
  where

open import Data.Fin.Properties using (_≟_)
import Data.Fin.Properties
open import Data.List.Properties using (length-tabulate)
open import Algebra.Polynomial.Base isField
import Ring.IntegerSolver polyRing as P
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; View; view; zero-poly; degree; leading; above)
open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse nontrivial using (Below; below; vanish; div; degree-below; below-degree)
open import Algebra.Polynomial.LinearRecurrence isField _≟_ inverse nontrivial using (xpow; coeff-xpow)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Row; Matrix; dot; Kernel)
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution; decide)
open import LinearAlgebra.WideKernel isField inverse nontrivial using (wide-kernel)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (zeroˡ; zeroʳ; +-identityˡ; +-identityʳ; distribˡ; distribʳ)
  renaming (*-identityˡ to *-idˡ)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (*-distribˡ-sum)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (toℕ; fromℕ<)
open import Data.List.Base using (List; []; _∷_; tabulate)
import Data.List.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

_≐_ : ∀ {k} → Row k → Row k → Set
x ≐ y = ∀ i → x i ≡ y i

------------------------------------------------------------------------
-- Linearity of dot in its second argument

module Dot where
  dotR+ : ∀ {k} (r x y : Row k) → dot r (λ i → x i + y i) ≡ dot r x + dot r y
  dotR+ {k} r x y = trans (sum-cong-≋ {k} (λ i → distribˡ (r i) (x i) (y i))) (∑-distrib-+ {k} _ _)

  dotR* : ∀ {k} c (r x : Row k) → dot r (λ i → c * x i) ≡ c * dot r x
  dotR* {k} c r x = trans (sum-cong-≋ {k} (λ i → solve 3 (λ r c x → r :* (c :* x) := c :* (r :* x)) refl (r i) c (x i))) (sym (*-distribˡ-sum {k} c _))

  dotR0 : ∀ {k} (r : Row k) → dot r (λ _ → 0#) ≡ 0#
  dotR0 {zero} r = refl
  dotR0 {suc k} r = trans (cong₂ _+_ (zeroʳ (r Fin.zero)) (dotR0 (λ i → r (Fin.suc i)))) (+-identityˡ 0#)

  dot-cong′ : ∀ {k} (r : Row k) {x y} → x ≐ y → dot r x ≡ dot r y
  dot-cong′ {k} r e = sum-cong-≋ {k} (λ i → cong (r i *_) (e i))

open Dot public

------------------------------------------------------------------------
-- The action of a polynomial on a vector

apply : Poly → Row n → Row n
apply [] w r = 0#
apply (c ∷ p) w r = c * w r + dot (A r) (apply p w)

private
  apply-zero : ∀ {p} w → p ≈ₚ [] → ∀ r → apply p w r ≡ 0#
  apply-zero {[]} w e r = refl
  apply-zero {c ∷ p} w e r = trans (cong₂ _+_ (trans (cong (_* w r) (at e zero)) (zeroˡ _))
    (trans (dot-cong′ (A r) (apply-zero {p} w (coeffs λ i → at e (suc i)))) (dotR0 (A r)))) (+-identityˡ 0#)

apply-cong : ∀ {p p′} w → p ≈ₚ p′ → ∀ r → apply p w r ≡ apply p′ w r
apply-cong {[]} w e r = sym (apply-zero w (≈-sym e) r)
apply-cong {c ∷ p} {[]} w e r = apply-zero w e r
apply-cong {c ∷ p} {c′ ∷ p′} w e r = cong₂ (λ a b → a * w r + b) (≈-head e) (dot-cong′ (A r) (apply-cong w (≈-tail e)))

apply-+ : ∀ p p′ w r → apply (p +ₚ p′) w r ≡ apply p w r + apply p′ w r
apply-+ [] p′ w r = sym (+-identityˡ _)
apply-+ (c ∷ p) [] w r = sym (+-identityʳ _)
apply-+ (c ∷ p) (c′ ∷ p′) w r = trans (cong (λ u → (c + c′) * w r + u) (trans (dot-cong′ (A r) (apply-+ p p′ w)) (dotR+ (A r) (apply p w) (apply p′ w))))
  (solve 5 (λ c c′ w d d′ → (c :+ c′) :* w :+ (d :+ d′) := (c :* w :+ d) :+ (c′ :* w :+ d′)) refl c c′ (w r) (dot (A r) (apply p w)) (dot (A r) (apply p′ w)))

apply-· : ∀ c p w r → apply (c · p) w r ≡ c * apply p w r
apply-· c [] w r = sym (zeroʳ c)
apply-· c (a ∷ p) w r = trans (cong (λ u → (c * a) * w r + u) (trans (dot-cong′ (A r) (apply-· c p w)) (dotR* c (A r) (apply p w))))
  (solve 4 (λ c a w d → (c :* a) :* w :+ c :* d := c :* (a :* w :+ d)) refl c a (w r) (dot (A r) (apply p w)))

-- p(A) applied to 0 is 0.
apply-0 : ∀ p r → apply p (λ _ → 0#) r ≡ 0#
apply-0 [] r = refl
apply-0 (c ∷ p) r = trans (cong₂ _+_ (zeroʳ c) (trans (dot-cong′ (A r) (apply-0 p)) (dotR0 (A r)))) (+-identityˡ 0#)

-- (s·p)(A) = s(A)·p(A).
apply-* : ∀ s p w r → apply (s *ₚ p) w r ≡ apply s (apply p w) r
apply-* [] p w r = refl
apply-* (c ∷ s) p w r = trans (apply-+ (c · p) (0# ∷ s *ₚ p) w r)
  (trans (cong₂ _+_ (apply-· c p w r) (trans (cong (_+ dot (A r) (apply (s *ₚ p) w)) (zeroˡ (w r))) (+-identityˡ _)))
    (cong (λ u → c * apply p w r + u) (dot-cong′ (A r) (apply-* s p w))))

------------------------------------------------------------------------
-- Krylov vectors and coefficient rows

kry : ℕ → Row n
kry zero r = v r
kry (suc k) r = dot (A r) (kry k)

apply-xpow : ∀ k r → apply (xpow k) v r ≡ kry k r
apply-xpow zero r = trans (cong₂ _+_ (*-idˡ (v r)) (dotR0 (A r))) (+-identityʳ _)
apply-xpow (suc k) r = trans (cong₂ _+_ (zeroˡ (v r)) (dot-cong′ (A r) (apply-xpow k))) (+-identityˡ _)

-- Σⱼ xⱼ A^j v, the action of the polynomial with coefficient row x.
apply-tab : ∀ k (x : Row k) r → apply (tabulate x) v r ≡ sum {k} (λ j → x j * kry (toℕ j) r)
apply-tab zero x r = refl
apply-tab (suc k) x r = cong (λ u → x Fin.zero * v r + u) (trans (dot-cong′ (A r) (apply-tab k x′)) shift)
  where
  x′ : Row k
  x′ j = x (Fin.suc j)
  shift : dot (A r) (λ m → sum {k} (λ j → x′ j * kry (toℕ j) m)) ≡ sum {k} (λ j → x′ j * kry (suc (toℕ j)) r)
  shift = trans (sum-cong-≋ {n} (λ m → *-distribˡ-sum {k} (A r m) (λ j → x′ j * kry (toℕ j) m)))
    (trans (∑-comm {n} {k} (λ m j → A r m * (x′ j * kry (toℕ j) m)))
      (sum-cong-≋ {k} (λ j → trans (sum-cong-≋ {n} (λ m → solve 3 (λ a x y → a :* (x :* y) := x :* (a :* y)) refl (A r m) (x′ j) (kry (toℕ j) m)))
        (sym (*-distribˡ-sum {n} (x′ j) (λ m → A r m * kry (toℕ j) m))))))

-- p annihilates v.
Ann : Poly → Set
Ann p = ∀ r → apply p v r ≡ 0#

------------------------------------------------------------------------
-- Monic annihilators

private
  coeff-xpow-self : ∀ e → coeff (xpow e) e ≡ 1#
  coeff-xpow-self zero = refl
  coeff-xpow-self (suc e) = coeff-xpow-self e

  coeff-xpow-other : ∀ e j → j ≢ e → coeff (xpow e) j ≡ 0#
  coeff-xpow-other zero zero ne = ⊥-elim (ne refl)
  coeff-xpow-other zero (suc j) ne = refl
  coeff-xpow-other (suc e) zero ne = refl
  coeff-xpow-other (suc e) (suc j) ne = coeff-xpow-other e j (λ eq → ne (cong suc eq))

  coeff-tab-lt : ∀ {d} (x : Row d) j (lt : j < d) → coeff (tabulate x) j ≡ x (fromℕ< lt)
  coeff-tab-lt {suc d} x zero lt = refl
  coeff-tab-lt {suc d} x (suc j) (s≤s lt) = coeff-tab-lt (λ i → x (Fin.suc i)) j lt

  coeff-tab-ge : ∀ {d} (x : Row d) j → d ≤ j → coeff (tabulate x) j ≡ 0#
  coeff-tab-ge {zero} x j le = refl
  coeff-tab-ge {suc d} x (suc j) (s≤s le) = coeff-tab-ge (λ i → x (Fin.suc i)) j le

  length-tab : ∀ {k} (x : Row k) → Data.List.Base.length (tabulate x) ≡ k
  length-tab x = length-tabulate x

  toℕ-fromℕ<′ : ∀ {j d} (lt : j < d) → toℕ (fromℕ< lt) ≡ j
  toℕ-fromℕ<′ {zero} {suc d} (s≤s lt) = refl
  toℕ-fromℕ<′ {suc j} {suc d} (s≤s lt) = cong suc (toℕ-fromℕ<′ lt)

  neg-from : ∀ u w → u + w ≡ 0# → w ≡ - u
  neg-from u w h = trans (solve 2 (λ u w → w := (:- u) :+ (u :+ w)) refl u w)
    (trans (cong (λ t → - u + t) h) (+-identityʳ _))

  zero-from : ∀ u w → w ≡ - u → u + w ≡ 0#
  zero-from u w h = trans (cong (λ t → u + t) h) (CommutativeRing.-‿inverseʳ Ring u)

-- A monic polynomial of degree e is X^e + Σ_{j<e} xⱼXʲ.
decompose : ∀ {p e} → Degree p e → coeff p e ≡ 1# → p ≈ₚ xpow e +ₚ tabulate {n = e} (λ i → coeff p (toℕ i))
decompose {p} {e} D one = coeffs go
  where
  go : ∀ j → coeff p j ≡ coeff (xpow e +ₚ tabulate {n = e} (λ i → coeff p (toℕ i))) j
  go j = trans (body (ℕP.<-cmp j e)) (sym (coeff-+ (xpow e) _ j))
    where
    body : _ → coeff p j ≡ coeff (xpow e) j + coeff (tabulate {n = e} (λ i → coeff p (toℕ i))) j
    body (tri< lt ne _) = trans (cong (coeff p) refl)
      (trans (sym (+-identityˡ _)) (trans (cong₂ _+_ (sym (coeff-xpow-other e j (λ eq → ne eq))) (trans (cong (coeff p) (sym (toℕ-fromℕ<′ lt))) (sym (coeff-tab-lt (λ i → coeff p (toℕ i)) j lt)))) refl))
    body (tri≈ _ refl _) = trans one (trans (sym (+-identityʳ _)) (cong₂ _+_ (sym (coeff-xpow-self j)) (sym (coeff-tab-ge (λ i → coeff p (toℕ i)) j ℕP.≤-refl))))
    body (tri> _ ne gt) = trans (above D j gt) (trans (sym (+-identityˡ _)) (cong₂ _+_ (sym (coeff-xpow-other e j (λ eq → ne eq))) (sym (coeff-tab-ge (λ i → coeff p (toℕ i)) j (ℕP.<⇒≤ gt)))))

-- A nonzero annihilator of degree e gives a monic one of degree e.
monic-of : ∀ {q e} → Degree q e → Ann q → Σ (Row e) λ x → Ann (xpow e +ₚ tabulate x)
monic-of {q} {e} D ann = x , λ r → trans (sym (apply-cong v eq r)) (trans (apply-· u q v r) (trans (cong (u *_) (ann r)) (zeroʳ u)))
  where
  u = proj₁ (inverse (coeff q e) (leading D))
  inv = proj₂ (inverse (coeff q e) (leading D))
  one : coeff (u · q) e ≡ 1#
  one = trans (coeff-· u q e) (trans (CommutativeRing.*-comm Ring u _) inv)
  D′ : Degree (u · q) e
  D′ = degree-at (λ h → nontrivial (trans (sym one) h)) (λ k gt → trans (coeff-· u q k) (trans (cong (u *_) (above D k gt)) (zeroʳ u)))
  x : Row e
  x i = coeff (u · q) (toℕ i)
  eq : u · q ≈ₚ xpow e +ₚ tabulate x
  eq = decompose D′ one

-- The columns kry 0, …, kry (e − 1) and the right-hand side −kry e.
Kmat : ∀ e → Matrix n e
Kmat e r j = kry (toℕ j) r

rhs : ℕ → Row n
rhs e r = - kry e r

private
  tab-dot : ∀ e (x : Row e) r → sum {e} (λ j → x j * kry (toℕ j) r) ≡ dot (Kmat e r) x
  tab-dot e x r = sum-cong-≋ {e} (λ j → CommutativeRing.*-comm Ring _ _)

  ann-sum : ∀ e (x : Row e) r → apply (xpow e +ₚ tabulate x) v r ≡ kry e r + dot (Kmat e r) x
  ann-sum e x r = trans (apply-+ (xpow e) (tabulate x) v r) (cong₂ _+_ (apply-xpow e r) (trans (apply-tab e x r) (tab-dot e x r)))

from-solution : ∀ e x → Solution (Kmat e) (rhs e) x → Ann (xpow e +ₚ tabulate x)
from-solution e x sol r = trans (ann-sum e x r) (zero-from _ _ (sol r))

to-solution : ∀ e x → Ann (xpow e +ₚ tabulate x) → Solution (Kmat e) (rhs e) x
to-solution e x ann r = neg-from _ _ (trans (sym (ann-sum e x r)) (ann r))

-- A monic annihilator of degree e, or a proof that none exists.
decide-length : ∀ e → (Σ (Row e) λ x → Ann (xpow e +ₚ tabulate x)) ⊎ (∀ x → ¬ Ann (xpow e +ₚ tabulate x))
decide-length e with decide (Kmat e) (rhs e)
... | inj₁ (x , sol) = inj₁ (x , from-solution e x sol)
... | inj₂ none = inj₂ (λ x ann → none x (to-solution e x ann))

-- n + 1 vectors of Fⁿ are dependent: a monic annihilator of degree ≤ n exists.
private
  Result : Set
  Result = Σ ℕ λ e → e ≤ n × Σ (Row e) λ x → Ann (xpow e +ₚ tabulate x)

  coeff-tab-at : ∀ {k} (x : Row k) (i : Fin k) → coeff (tabulate x) (toℕ i) ≡ x i
  coeff-tab-at x i = trans (coeff-tab-lt x (toℕ i) (Data.Fin.Properties.toℕ<n i)) (cong x (Data.Fin.Properties.fromℕ<-toℕ i _))

  from-view : ∀ (x : Row (suc n)) (i : Fin (suc n)) → x i ≢ 0# → Ann (tabulate x) → View (tabulate x) → Result
  from-view x i nz ann (zero-poly z) = ⊥-elim (nz (trans (sym (coeff-tab-at x i)) (at z (toℕ i))))
  from-view x i nz ann (degree e D lt) =
    e , ℕP.≤-pred (subst (e <_) (length-tab x) lt) , monic-of D ann

annihilator-exists : Result
annihilator-exists = go (wide-kernel (Kmat (suc n)) (ℕP.n<1+n n))
  where
  go : (Σ (Row (suc n)) λ x → Kernel (Kmat (suc n)) x × Σ (Fin (suc n)) λ i → x i ≢ 0#) → Result
  go (x , ker , i , nz) = from-view x i nz (λ r → trans (apply-tab (suc n) x r) (trans (tab-dot (suc n) x r) (ker r))) (view (tabulate x))

------------------------------------------------------------------------
-- The minimal annihilator

record Annihilator : Set where
  field
    L : ℕ
    L≤n : L ≤ n
    coefficients : Row L
    -- p = X^L + Σ cⱼXʲ annihilates v, and A^L v is the first Krylov vector
    -- in the span of the earlier ones.
    annihilates : Ann (xpow L +ₚ tabulate coefficients)
    -- No nonzero polynomial below degree L annihilates v.
    minimal : ∀ q → Below q L → Ann q → q ≈ₚ []

private
  minimal-from : ∀ L → (∀ d → d < L → ∀ x → ¬ Ann (xpow d +ₚ tabulate x)) → ∀ q → Below q L → Ann q → q ≈ₚ []
  minimal-from L none q B ann = go (view q)
    where
    go : View q → q ≈ₚ []
    go (zero-poly z) = z
    go (degree e D lt) = ⊥-elim (none e (below-degree D B) (proj₁ (monic-of D ann)) (proj₂ (monic-of D ann)))

krylov : Annihilator
krylov = go n 0 refl (λ d ())
  where
  go : ∀ k i → i ℕ.+ k ≡ n → (∀ d → d < i → ∀ x → ¬ Ann (xpow d +ₚ tabulate x)) → Annihilator
  go k i e below-i with decide-length i
  ... | inj₁ (x , a) = record { L = i ; L≤n = subst (i ≤_) e (ℕP.m≤m+n i k) ; coefficients = x ; annihilates = a ; minimal = minimal-from i below-i }
  ... | inj₂ none = next k e
    where
    step : ∀ d → d < suc i → ∀ x → ¬ Ann (xpow d +ₚ tabulate x)
    step d (s≤s d≤i) x with ℕP.m≤n⇒m<n∨m≡n d≤i
    ... | inj₁ lt = below-i d lt x
    ... | inj₂ refl = none x
    next : ∀ k → i ℕ.+ k ≡ n → Annihilator
    next zero e = ⊥-elim (dead annihilator-exists (ℕP.≤-reflexive (sym (trans (sym (ℕP.+-identityʳ i)) e))))
      where
      dead : Result → n ≤ i → ⊥
      dead (e₀ , e₀≤n , x₀ , a₀) n≤i with ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-trans e₀≤n n≤i)
      ... | inj₁ lt = below-i e₀ lt x₀ a₀
      ... | inj₂ refl = none x₀ a₀
    next (suc k′) e = go k′ (suc i) (trans (sym (ℕP.+-suc i k′)) e) step

------------------------------------------------------------------------
-- Consequences of minimality

private
  apply-arg : ∀ s {w w′ : Row n} → w ≐ w′ → ∀ r → apply s w r ≡ apply s w′ r
  apply-arg [] e r = refl
  apply-arg (c ∷ s) e r = cong₂ _+_ (cong (c *_) (e r)) (dot-cong′ (A r) (apply-arg s e))

  ann-multiple : ∀ s {p} → Ann p → Ann (s *ₚ p)
  ann-multiple s {p} ann r = trans (apply-* s p v r) (trans (apply-arg s ann r) (apply-0 s r))

  below-tab : ∀ {k} (c : Row k) → Below (tabulate c) k
  below-tab c = below λ j le → coeff-tab-ge c j le

  tab-coeffs : ∀ {r k} → Below r k → r ≈ₚ tabulate {n = k} (λ i → coeff r (toℕ i))
  tab-coeffs {r} {k} B = coeffs go
    where
    go : ∀ j → coeff r j ≡ coeff (tabulate {n = k} (λ i → coeff r (toℕ i))) j
    go j with ℕP.<-cmp j k
    ... | tri< lt _ _ = trans (cong (coeff r) (sym (toℕ-fromℕ<′ lt))) (sym (coeff-tab-lt (λ i → coeff r (toℕ i)) j lt))
    ... | tri≈ _ refl _ = trans (vanish B j ℕP.≤-refl) (sym (coeff-tab-ge _ j ℕP.≤-refl))
    ... | tri> _ _ gt = trans (vanish B j (ℕP.<⇒≤ gt)) (sym (coeff-tab-ge _ j (ℕP.<⇒≤ gt)))

private
  snoc-lt : ∀ r c j → j < Data.List.Base.length r → coeff (r Data.List.Base.++ c ∷ []) j ≡ coeff r j
  snoc-lt [] c j ()
  snoc-lt (a ∷ r) c zero lt = refl
  snoc-lt (a ∷ r) c (suc j) (s≤s lt) = snoc-lt r c j lt

  snoc-eq : ∀ r c → coeff (r Data.List.Base.++ c ∷ []) (Data.List.Base.length r) ≡ c
  snoc-eq [] c = refl
  snoc-eq (a ∷ r) c = snoc-eq r c

  snoc-gt : ∀ r c j → Data.List.Base.length r < j → coeff (r Data.List.Base.++ c ∷ []) j ≡ 0#
  snoc-gt [] c zero ()
  snoc-gt [] c (suc j) lt = refl
  snoc-gt (a ∷ r) c (suc j) (s≤s lt) = snoc-gt r c j lt

module Properties (K : Annihilator) where
  open Annihilator K

  p : Poly
  p = xpow L +ₚ tabulate coefficients

  p-monic : coeff p L ≡ 1#
  p-monic = trans (coeff-+ (xpow L) (tabulate coefficients) L) (trans (cong₂ _+_ (coeff-xpow-self L) (coeff-tab-ge coefficients L ℕP.≤-refl)) (+-identityʳ _))

  p-degree : Degree p L
  p-degree = degree-at (λ h → nontrivial (trans (sym p-monic) h)) λ j gt →
    trans (coeff-+ (xpow L) (tabulate coefficients) j) (trans (cong₂ _+_ (coeff-xpow-other L j (λ eq → ℕP.<-irrefl (sym eq) gt)) (coeff-tab-ge coefficients j (ℕP.<⇒≤ gt))) (+-identityʳ _))

  -- v, Av, …, A^(L−1)v are linearly independent.
  independent : ∀ (c : Row L) → (∀ r → sum {L} (λ j → c j * kry (toℕ j) r) ≡ 0#) → ∀ i → c i ≡ 0#
  independent c z i = trans (sym (coeff-tab-at c i)) (at (minimal (tabulate c) (below-tab c) (λ r → trans (apply-tab L c r) (z r))) (toℕ i))

  -- Every annihilator is a multiple of p.
  annihilator-divides : ∀ q → Ann q → Σ Poly λ s → q ≈ₚ s *ₚ p
  annihilator-divides q ann with div q p p-degree
  ... | s , r , eq , B = s , ≈-trans eq (≈-trans (+-congʳ-≈ r≈0) (+-identityʳₚ _))
    where
    +-congʳ-≈ : ∀ {r} → r ≈ₚ [] → s *ₚ p +ₚ r ≈ₚ s *ₚ p +ₚ []
    +-congʳ-≈ e = +-cong ≈-refl e
    r≈0 : r ≈ₚ []
    r≈0 = minimal r B (λ x → neg-zero (trans (sym (apply-+ (s *ₚ p) r v x)) (trans (sym (apply-cong v eq x)) (ann x))) (ann-multiple s annihilates x))
      where
      neg-zero : ∀ {x} → apply (s *ₚ p) v x + apply r v x ≡ 0# → apply (s *ₚ p) v x ≡ 0# → apply r v x ≡ 0#
      neg-zero {x} h z = trans (sym (+-identityˡ _)) (trans (cong (λ t → t + apply r v x) (sym z)) h)

  -- Every Krylov vector lies in the span of the first L.
  span-contains : ∀ k → Σ (Row L) λ c → ∀ r → kry k r ≡ sum {L} (λ j → c j * kry (toℕ j) r)
  span-contains k with div (xpow k) p p-degree
  ... | s , r , eq , B = (λ i → coeff r (toℕ i)) , λ x →
    trans (sym (apply-xpow k x)) (trans (apply-cong v eq x) (trans (apply-+ (s *ₚ p) r v x)
      (trans (cong (λ t → t + apply r v x) (ann-multiple s annihilates x)) (trans (+-identityˡ _)
        (trans (apply-cong v (tab-coeffs B) x) (apply-tab L (λ i → coeff r (toℕ i)) x))))))

  -- The span is invariant under A: A·kry i = kry (i + 1).
  invariant : ∀ (i : Fin L) → Σ (Row L) λ c → ∀ r → dot (A r) (kry (toℕ i)) ≡ sum {L} (λ j → c j * kry (toℕ j) r)
  invariant i = span-contains (suc (toℕ i))

  -- p is the only monic annihilator of degree L.
  unique : ∀ p′ → Degree p′ L → coeff p′ L ≡ 1# → Ann p′ → p′ ≈ₚ p
  unique p′ D one ann = coeffs λ j → diff j (at d≈0 j)
    where
    m1 = - 1#
    d : Poly
    d = p′ +ₚ (m1 · p)
    coeff-d : ∀ j → coeff d j ≡ coeff p′ j + m1 * coeff p j
    coeff-d j = trans (coeff-+ p′ (m1 · p) j) (cong (λ t → coeff p′ j + t) (coeff-· m1 p j))
    small : Below d L
    small = below λ j le → trans (coeff-d j) (high j (ℕP.m≤n⇒m<n∨m≡n le))
      where
      high : ∀ j → (L < j) ⊎ (L ≡ j) → coeff p′ j + m1 * coeff p j ≡ 0#
      high j (inj₁ lt) = trans (cong₂ _+_ (above D j lt) (cong (m1 *_) (above p-degree j lt))) (trans (cong (_+ m1 * 0#) refl) (trans (cong (λ t → 0# + t) (zeroʳ m1)) (+-identityˡ 0#)))
      high j (inj₂ refl) = trans (cong₂ _+_ one (cong (m1 *_) p-monic)) (trans (cong (λ t → 1# + t) (CommutativeRing.*-identityʳ Ring m1)) (CommutativeRing.-‿inverseʳ Ring 1#))
    ann-d : Ann d
    ann-d r = trans (apply-+ p′ (m1 · p) v r) (trans (cong₂ _+_ (ann r) (trans (apply-· m1 p v r) (cong (m1 *_) (annihilates r)))) (trans (cong (λ t → 0# + t) (zeroʳ m1)) (+-identityˡ 0#)))
    d≈0 : d ≈ₚ []
    d≈0 = minimal d small ann-d
    diff : ∀ j → coeff d j ≡ 0# → coeff p′ j ≡ coeff p j
    diff j z = trans (solve 2 (λ a b → a := (a :+ (:- (con (+ 1)) :* b)) :+ b) refl (coeff p′ j) (coeff p j))
      (trans (cong (λ t → t + coeff p j) (trans (sym (coeff-d j)) z)) (+-identityˡ _))

  -- p as a list: the coefficients c₀, …, c_{L−1}, 1.
  p-list : List (Fin q)
  p-list = tabulate coefficients Data.List.Base.++ 1# ∷ []

  p-list≈p : p-list ≈ₚ p
  p-list≈p = coeffs go
    where
    len : Data.List.Base.length (tabulate coefficients) ≡ L
    len = length-tab coefficients
    go : ∀ j → coeff p-list j ≡ coeff p j
    go j = trans (body (ℕP.<-cmp j L)) (sym (coeff-+ (xpow L) (tabulate coefficients) j))
      where
      body : _ → coeff p-list j ≡ coeff (xpow L) j + coeff (tabulate coefficients) j
      body (tri< lt ne _) = trans (snoc-lt (tabulate coefficients) 1# j (subst (j <_) (sym len) lt))
        (trans (sym (+-identityˡ _)) (cong (λ t → t + coeff (tabulate coefficients) j) (sym (coeff-xpow-other L j ne))))
      body (tri≈ _ refl _) = trans (subst (λ m → coeff p-list m ≡ 1#) len (snoc-eq (tabulate coefficients) 1#))
        (trans (sym (+-identityʳ _)) (cong₂ _+_ (sym (coeff-xpow-self j)) (sym (coeff-tab-ge coefficients j ℕP.≤-refl))))
      body (tri> _ ne gt) = trans (snoc-gt (tabulate coefficients) 1# j (subst (_< j) (sym len) gt))
        (trans (sym (+-identityˡ _)) (cong₂ _+_ (sym (coeff-xpow-other L j ne)) (sym (coeff-tab-ge coefficients j (ℕP.<⇒≤ gt)))))

  p-list-annihilates : Ann p-list
  p-list-annihilates r = trans (apply-cong v p-list≈p r) (annihilates r)

-- Coefficients of tabulated polynomials.
coeff-tab-lt′ : ∀ {d} (x : Row d) j (lt : j < d) → coeff (tabulate x) j ≡ x (fromℕ< lt)
coeff-tab-lt′ = coeff-tab-lt

toℕ-fromℕ<″ : ∀ {j d} (lt : j < d) → toℕ (fromℕ< lt) ≡ j
toℕ-fromℕ<″ = toℕ-fromℕ<′

tab-coeffs′ : ∀ {r k} → Below r k → r ≈ₚ tabulate {n = k} (λ i → coeff r (toℕ i))
tab-coeffs′ = tab-coeffs

below-tab′ : ∀ {k} (c : Row k) → Below (tabulate c) k
below-tab′ = below-tab

coeff-tab-ge′ : ∀ {d} (x : Row d) j → d ≤ j → coeff (tabulate x) j ≡ 0#
coeff-tab-ge′ = coeff-tab-ge

length-tab′ : ∀ {k} (x : Row k) → Data.List.Base.length (tabulate x) ≡ k
length-tab′ = length-tab
