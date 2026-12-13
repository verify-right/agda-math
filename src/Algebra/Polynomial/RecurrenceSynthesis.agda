{-# OPTIONS --safe --without-K #-}
-- Reference synthesis of the shortest connection polynomial.
--
-- A connection polynomial c of length d for a sequence a of length N
-- (`LinearRecurrence.Connection`) is equivalent to the vanishing of the
-- coefficients of c·a at the positions d, …, N − 1 (`from-gap`, `gap`).
-- For c = 1 + c₁X + … + c_d X^d, this is the affine system
--     Σᵢ cᵢ · a_{j−i} = −a_j     (d ≤ j < N)
-- in the unknowns c₁, …, c_d (`system`). `LinearAlgebra.AffineSolve.decide`
-- either solves it or refutes it, and a refutation holds for every c.
-- The length N is always feasible (c = 1), so the least feasible length
-- exists and is found by testing d = 0, 1, …, N (`synthesize`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.RecurrenceSynthesis {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
import Ring.IntegerSolver polyRing as P
open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse 1≢0 using (Below; below; vanish)
open import Algebra.Polynomial.LinearRecurrence isField _≟_ inverse 1≢0 using (xpow; coeff-xpow; Connection; gap)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; :-_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n; _∸_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; take; drop; tabulate)
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ<n)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Row; Matrix; dot)
open import LinearAlgebra.AffineSolve isField _≟_ inverse 1≢0 using (Solution; decide)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

------------------------------------------------------------------------
-- Truncation split: p = take d p + X^N · drop N p when p has no
-- coefficients at d, …, N − 1.

private
  zero≡ : ∀ x → 0# + x ≡ x
  zero≡ x = CommutativeRing.+-identityˡ Ring x

  coeff-take< : ∀ d p j → j < d → coeff (take d p) j ≡ coeff p j
  coeff-take< zero p j ()
  coeff-take< (suc d) [] j lt = refl
  coeff-take< (suc d) (a ∷ p) zero lt = refl
  coeff-take< (suc d) (a ∷ p) (suc j) (s≤s lt) = coeff-take< d p j lt

  coeff-take≥ : ∀ d p j → d ≤ j → coeff (take d p) j ≡ 0#
  coeff-take≥ zero p j le = refl
  coeff-take≥ (suc d) [] j le = refl
  coeff-take≥ (suc d) (a ∷ p) (suc j) (s≤s le) = coeff-take≥ d p j le

  coeff-drop : ∀ N p j → coeff (drop N p) j ≡ coeff p (N ℕ.+ j)
  coeff-drop zero p j = refl
  coeff-drop (suc N) [] j = refl
  coeff-drop (suc N) (a ∷ p) j = coeff-drop N p j

  -- Multiplying by X^N shifts the coefficients by N.
  coeff-xpow≥ : ∀ N s j → coeff (s *ₚ xpow N) (N ℕ.+ j) ≡ coeff s j
  coeff-xpow≥ zero s j = trans (at (P.solve 1 (λ t → t P.:* P.con (+ 1) P.:= t) ≈-refl s) j) refl
  coeff-xpow≥ (suc N) s j = trans (at (*-shift s (xpow N)) (suc (N ℕ.+ j))) (coeff-xpow≥ N s j)

-- The coefficients at d, …, N − 1 vanish, so c·a ≡ r (mod X^N) with deg r < d.
from-gap : ∀ {d N} (c a : Poly) → d ≤ N → coeff c 0 ≡ 1# → Below c (suc d) →
  (∀ j → d ≤ j → j < N → coeff (c *ₚ a) j ≡ 0#) → Connection d N a c
from-gap {d} {N} c a dN c₀ cs g = record
  { constant = c₀
  ; c-small = cs
  ; r = take d p
  ; s = -ₚ drop N p
  ; equation = coeffs eq
  ; r-small = below λ j le → coeff-take≥ d p j le
  }
  where
  p = c *ₚ a
  q = -ₚ drop N p
  tail : ∀ i → 0# ≡ coeff (q *ₚ xpow N) (N ℕ.+ i) + coeff p (N ℕ.+ i)
  tail i = trans (sym (CommutativeRing.-‿inverseˡ Ring (coeff p (N ℕ.+ i))))
    (cong (λ v → v + coeff p (N ℕ.+ i)) (sym (trans (coeff-xpow≥ N q i) (trans (coeff-neg (drop N p) i) (cong -_ (coeff-drop N p i))))))
  cases : ∀ j → Dec (j < d) → Dec (j < N) → coeff (take d p) j ≡ coeff (q *ₚ xpow N) j + coeff p j
  cases j (yes lt) _ = trans (coeff-take< d p j lt)
    (trans (sym (zero≡ _)) (cong (λ v → v + coeff p j) (sym (coeff-xpow N q j (ℕP.<-≤-trans lt dN)))))
  cases j (no ¬lt) (yes jN) = trans (coeff-take≥ d p j (ℕP.≮⇒≥ ¬lt))
    (trans (sym (g j (ℕP.≮⇒≥ ¬lt) jN)) (trans (sym (zero≡ _)) (cong (λ v → v + coeff p j) (sym (coeff-xpow N q j jN)))))
  cases j (no ¬lt) (no ¬jN) = trans (coeff-take≥ d p j (ℕP.≮⇒≥ ¬lt))
    (subst (λ k → 0# ≡ coeff (q *ₚ xpow N) k + coeff p k) (ℕP.m+[n∸m]≡n (ℕP.≮⇒≥ ¬jN)) (tail (j ∸ N)))
  eq : ∀ j → coeff (take d p) j ≡ coeff (q *ₚ xpow N +ₚ p) j
  eq j = trans (cases j (j ℕP.<? d) (j ℕP.<? N)) (sym (coeff-+ (q *ₚ xpow N) p j))

------------------------------------------------------------------------
-- The linear system for the unknowns c₁, …, c_d

-- Convolution with a coefficient row: coefficient n of (x₀, …, x_{k−1})·a.
private
  module _ (a : Poly) where
    conv : ∀ k (x : Row k) n → k ≤ suc n →
      coeff (tabulate x *ₚ a) n ≡ sum {k} (λ i → x i * coeff a (n ∸ toℕ i))
    conv-tail : ∀ k (x : Row (suc k)) n → suc k ≤ suc n →
      coeff (0# ∷ tabulate (λ i → x (Fin.suc i)) *ₚ a) n ≡ sum {k} (λ i → x (Fin.suc i) * coeff a (n ∸ suc (toℕ i)))

    conv zero x n le = refl
    conv (suc k) x n le = trans (coeff-*-cons (x Fin.zero) (tabulate (λ i → x (Fin.suc i))) a n)
      (cong (λ v → x Fin.zero * coeff a n + v) (conv-tail k x n le))

    conv-tail zero x zero le = refl
    conv-tail zero x (suc n) le = refl
    conv-tail (suc k) x zero (s≤s ())
    conv-tail (suc k) x (suc n) (s≤s le) = conv (suc k) (λ i → x (Fin.suc i)) n le

-- Row j of the system is dot (M j) x = b j.
system : (a : Poly) (d N : ℕ) → Matrix (N ∸ d) d
system a d N j i = coeff a (d ℕ.+ toℕ j ∸ suc (toℕ i))

rhs : (a : Poly) (d N : ℕ) → Row (N ∸ d)
rhs a d N j = - coeff a (d ℕ.+ toℕ j)

private
  lin-at : ∀ a d (x : Row d) m → d ≤ m →
    coeff ((1# ∷ tabulate x) *ₚ a) m ≡ coeff a m + sum {d} (λ i → x i * coeff a (m ∸ suc (toℕ i)))
  lin-at a zero x zero le = trans (coeff-*-cons 1# [] a 0) (cong₂ _+_ (CommutativeRing.*-identityˡ Ring _) refl)
  lin-at a (suc d) x zero ()
  lin-at a d x (suc m) le = trans (coeff-*-cons 1# (tabulate x) a (suc m)) (cong₂ _+_ (CommutativeRing.*-identityˡ Ring _) (conv a d x m le))

  dot-system : ∀ a d N (x : Row d) (j : Fin (N ∸ d)) →
    dot (system a d N j) x ≡ sum {d} (λ i → x i * coeff a (d ℕ.+ toℕ j ∸ suc (toℕ i)))
  dot-system a d N x j = sum-cong-≋ {d} (λ i → CommutativeRing.*-comm Ring _ _)

  neg-from : ∀ u v → u + v ≡ 0# → v ≡ - u
  neg-from u v h = trans (solve 2 (λ u v → v := (:- u) :+ (u :+ v)) refl u v)
    (trans (cong (λ v → - u + v) h) (CommutativeRing.+-identityʳ Ring _))

  zero-from : ∀ u v → v ≡ - u → u + v ≡ 0#
  zero-from u v h = trans (cong (λ v → u + v) h) (CommutativeRing.-‿inverseʳ Ring u)

  coeff-tab-lt : ∀ {d} (x : Row d) n (lt : n < d) → coeff (tabulate x) n ≡ x (fromℕ< lt)
  coeff-tab-lt {suc d} x zero lt = refl
  coeff-tab-lt {suc d} x (suc n) (s≤s lt) = coeff-tab-lt (λ i → x (Fin.suc i)) n lt

  coeff-tab-ge : ∀ {d} (x : Row d) n → d ≤ n → coeff (tabulate x) n ≡ 0#
  coeff-tab-ge {zero} x n le = refl
  coeff-tab-ge {suc d} x (suc n) (s≤s le) = coeff-tab-ge (λ i → x (Fin.suc i)) n le

  lt-sub : ∀ d N k → k < N ∸ d → d ℕ.+ k < N
  lt-sub zero N k lt = lt
  lt-sub (suc d) zero k ()
  lt-sub (suc d) (suc N) k lt = s≤s (lt-sub d N k lt)

  position : ∀ d N j → d ≤ j → j < N → Σ (Fin (N ∸ d)) λ j′ → d ℕ.+ toℕ j′ ≡ j
  position d N j dj jN = j′ , trans (cong (λ v → d ℕ.+ v) (toℕ-fromℕ< lt)) (ℕP.m+[n∸m]≡n dj)
    where lt = ℕP.∸-monoˡ-< jN dj
          j′ = fromℕ< lt

-- A solution of the system is a connection polynomial of length d ≤ N.
from-solution : ∀ a d N → d ≤ N → ∀ x → Solution (system a d N) (rhs a d N) x → Connection d N a (1# ∷ tabulate x)
from-solution a d N dN x sol = from-gap (1# ∷ tabulate x) a dN refl bel gp
  where
  bel : Below (1# ∷ tabulate x) (suc d)
  bel = below λ { zero () ; (suc n) (s≤s le) → coeff-tab-ge x n le }
  gp : ∀ j → d ≤ j → j < N → coeff ((1# ∷ tabulate x) *ₚ a) j ≡ 0#
  gp j dj jN with position d N j dj jN
  ... | j′ , refl = trans (lin-at a d x (d ℕ.+ toℕ j′) (ℕP.m≤m+n d _))
    (trans (cong (λ v → coeff a (d ℕ.+ toℕ j′) + v) (trans (sym (dot-system a d N x j′)) (sol j′)))
           (zero-from _ _ refl))

-- Every connection polynomial of length d comes from a solution.
to-solution : ∀ {a d N c} → Connection d N a c → Σ (Row d) λ x → Solution (system a d N) (rhs a d N) x
to-solution {a} {d} {N} {c} C = x , λ j → trans (dot-system a d N x j) (neg-from _ _ (trans (sym (lin-at a d x _ (ℕP.m≤m+n d _))) (trans (sym (at (*-congˡ a c≈) _)) (gp j))))
  where
  x : Row d
  x i = coeff c (suc (toℕ i))
  c≈ : c ≈ₚ 1# ∷ tabulate x
  c≈ = coeffs λ { zero → Connection.constant C
               ; (suc n) → go n (n ℕP.<? d) }
    where
    go : ∀ n → Dec (n < d) → coeff c (suc n) ≡ coeff (tabulate x) n
    go n (yes lt) = trans (cong (λ k → coeff c (suc k)) (sym (toℕ-fromℕ< lt))) (sym (coeff-tab-lt x n lt))
    go n (no ¬lt) = trans (vanish (Connection.c-small C) (suc n) (s≤s (ℕP.≮⇒≥ ¬lt))) (sym (coeff-tab-ge x n (ℕP.≮⇒≥ ¬lt)))
  gp : ∀ j → coeff (c *ₚ a) (d ℕ.+ toℕ j) ≡ 0#
  gp j = gap C (d ℕ.+ toℕ j) (ℕP.m≤m+n d _) (lt-sub d N (toℕ j) (toℕ<n j))

------------------------------------------------------------------------
-- Deciding a length, and the least feasible length

-- A connection polynomial of length d, or a proof that none exists.
decide-length : ∀ a d N → d ≤ N → (Σ Poly λ c → Connection d N a c) ⊎ (∀ c → ¬ Connection d N a c)
decide-length a d N dN with decide (system a d N) (rhs a d N)
... | inj₁ (x , sol) = inj₁ (_ , from-solution a d N dN x sol)
... | inj₂ none = inj₂ (λ c C → none (proj₁ (to-solution C)) (proj₂ (to-solution C)))

-- The sequence itself is a connection of length N.
full-length : ∀ a N → Connection N N a (const 1#)
full-length a N = from-gap (const 1#) a ℕP.≤-refl refl
  (below λ { zero () ; (suc n) _ → refl }) (λ j Nj jN → ⊥-elim (ℕP.<⇒≱ jN Nj))

record Synthesis (a : Poly) (N : ℕ) : Set where
  field
    length : ℕ
    length≤N : length ≤ N
    connection : Poly
    correct : Connection length N a connection
    -- No shorter recurrence exists.
    minimal : ∀ d → d < length → ∀ c → ¬ Connection d N a c

synthesize : ∀ a N → Synthesis a N
synthesize a N = go N 0 refl (λ d ())
  where
  go : ∀ k i → i ℕ.+ k ≡ N → (∀ d → d < i → ∀ c → ¬ Connection d N a c) → Synthesis a N
  go k i e below-i with decide-length a i N (subst (i ≤_) e (ℕP.m≤m+n i k))
  ... | inj₁ (c , C) = record { length = i ; length≤N = subst (i ≤_) e (ℕP.m≤m+n i k) ; connection = c ; correct = C ; minimal = below-i }
  go zero i e below-i | inj₂ none = ⊥-elim (none _ (subst (λ n → Connection n N a (const 1#)) (sym (trans (sym (ℕP.+-identityʳ i)) e)) (full-length a N)))
  go (suc k) i e below-i | inj₂ none = go k (suc i) (trans (sym (ℕP.+-suc i k)) e) step
    where
    step : ∀ d → d < suc i → ∀ c → ¬ Connection d N a c
    step d (s≤s d≤i) with ℕP.m≤n⇒m<n∨m≡n d≤i
    ... | inj₁ lt = below-i d lt
    ... | inj₂ refl = none
