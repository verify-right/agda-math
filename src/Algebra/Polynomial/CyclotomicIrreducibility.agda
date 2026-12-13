{-# OPTIONS --safe --without-K #-}
-- Irreducibility of Φₙ = 1 + X + … + X^(n−1) over 𝔽₂.
--
-- Theorem (`irreducible`). Let n be an odd prime such that 2 has
-- multiplicative order n − 1 modulo n, that is, n ∤ 2^r − 1 for
-- 0 < r < n − 1. Then Φₙ is irreducible over 𝔽₂.
--
-- Proof. Let g be an irreducible factor of Φₙ (`IrreducibleFactor`) and
-- K = 𝔽₂[X]/(g), a field (`CanonicalQuotient.Field`), with α the class
-- of X. Then Φₙ(α) = 0, so (α − 1)Φₙ(α) = αⁿ − 1 gives αⁿ = 1; and
-- α ≠ 1 because Φₙ(1) = n·1 = 1. Since n is prime, α has order n
-- (`Order.Period.prime-power-minimal`). The coefficients of g are fixed
-- by squaring, so α, α², α⁴, … are roots of g (`Frobenius.frobenius-root`).
-- If α^(2^i) = α^(2^j) with i < j < n − 1, then n ∣ 2^i(2^(j−i) − 1), so
-- n ∣ 2^(j−i) − 1, which the order hypothesis excludes. Hence g has n − 1
-- distinct roots in K and deg g ≥ n − 1 (`Roots.Domain.roots-bound`).
-- As g ∣ Φₙ, deg g = n − 1 for every irreducible factor g, so every
-- nonconstant divisor of Φₙ has degree n − 1.
--
-- The field is any field in which 1 + 1 = 0 and c² = c for every c,
-- which characterizes 𝔽₂. No splitting field is constructed.
-- Reference: R. Lidl, H. Niederreiter, Finite Fields, 2nd ed., CUP, 1997,
--   Theorem 2.47 (degree of the irreducible factors of the cyclotomic
--   polynomial Qₙ over 𝔽_q is the order of q modulo n).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Membership.Propositional using (_∈_)
module Algebra.Polynomial.CyclotomicIrreducibility {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (elements : List A) (complete : ∀ a → a ∈ elements)
  (char2 : 𝟙 ⊕ 𝟙 ≡ 𝟘) (idem : ∀ c → c ⊗ c ≡ c)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
open import Algebra.Polynomial.Congruence isField
open import Algebra.Polynomial.FieldQuotient isField _≟_ inverse
import Algebra.Polynomial.CanonicalQuotient isField _≟_ inverse as CQ
import Algebra.Polynomial.Base as PBase
open CommutativeRing Ring using (+-identityʳ; +-identityˡ)
open import Algebra.Polynomial.IrreducibleFactor isField _≟_ inverse 1≢0 elements complete
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; _∸_; ≢-nonZero⁻¹)
import Data.Nat.Properties as ℕP
open import Data.List.Base as L using ([]; _∷_; map; length; replicate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Nat.Primality
open import Data.Nat.Divisibility using () renaming (_∣_ to _∣ℕ_)
import Algebra.Polynomial.Degree
import Algebra.Polynomial.Roots
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
import Data.List.Properties as LP
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂; subst)

-- Φₙ = 1 + X + … + X^(n−1).
Φ : ℕ → Poly
Φ n = replicate n 1#

------------------------------------------------------------------------
-- The quotient by an irreducible factor.

------------------------------------------------------------------------
-- Degrees of divisors.

open Deg.Domain integral using (degree-*)

divisor-degree : ∀ {g h a b} → g ∣ h → Degree g a → Degree h b → a ≤ b
divisor-degree {g} {h} {a} (divides u eu) Dg Dh with view u
... | zero-poly zu = ⊥-elim (degree-nonzero Dh (≈-trans eu (zero-* g zu)))
... | degree c U _ = subst (a ≤_) (degree-unique (degree-cong (≈-sym eu) (degree-* U Dg)) Dh) (ℕP.m≤n+m a c)

Φ-degree : ∀ k → Degree (Φ (suc k)) k
Φ-degree zero = degree-at 1≢0 λ { (suc n) _ → refl }
Φ-degree (suc k) = shift (Φ-degree k)

module Factor {e : ℕ} (g : Poly) (I : Irreducible g e) where
  D : Degree g (suc e)
  D = Irreducible.f-degree I

  Elem = CQ.Elem g D
  norm : Poly → Elem
  norm = CQ.norm g D
  toP : Elem → Poly
  toP = CQ.toP g D

  K : CommutativeRing _ _
  K = record { isCommutativeRing = CQ.isCommutativeRing g D }
  open CommutativeRing K public using () renaming (_+_ to _+ₖ_; _*_ to _*ₖ_; 0# to 0ₖ; 1# to 1ₖ)

  -- norm is a ring homomorphism.
  norm-+ : ∀ p q → norm (p +ₚ q) ≡ norm p +ₖ norm q
  norm-+ p q = CQ.norm-unique g D (mod-+ (mod-sym (CQ.norm-correct g D p)) (mod-sym (CQ.norm-correct g D q)))

  norm-* : ∀ p q → norm (p *ₚ q) ≡ norm p *ₖ norm q
  norm-* p q = CQ.norm-unique g D (mod-* (mod-sym (CQ.norm-correct g D p)) (mod-sym (CQ.norm-correct g D q)))

  norm-cong : ∀ p q → p ≈ₚ q → norm p ≡ norm q
  norm-cong p q e = CQ.norm-unique g D (≈⇒≈[] e)

  -- The coefficient map and evaluation at α = [X].
  ι : A → Elem
  ι c = norm (const c)

  α : Elem
  α = norm X

  module PK = PBase (CQ.isCommutativeRing g D)

  evaluate : ∀ p → PK.eval (map ι p) α ≡ norm p
  evaluate [] = refl
  evaluate (c ∷ p) = trans (cong (ι c +ₖ_) (cong (α *ₖ_) (evaluate p)))
    (trans (cong (ι c +ₖ_) (sym (norm-* X p))) (trans (sym (norm-+ (const c) (X *ₚ p)))
      (norm-cong (const c +ₚ X *ₚ p) (c ∷ p) (≈-trans (+-cong {const c} ≈-refl (≈-trans (shift-* (const 1#) p) (cons-cong refl (*-identityˡ p))))
        (cons-cong (+-identityʳ c) ≈-refl)))))

  -- The class of a constant is zero only for the zero constant.
  ι-zero : ∀ c → ι c ≡ 0ₖ → c ≡ 0#
  ι-zero c eq = at (unique-representative D (s≤s z≤n) z≤n
    (mod-trans (mod-sym (CQ.norm-correct g D (const c))) (mod-trans (≈⇒≈[] (≡⇒≈ (cong toP eq))) (CQ.norm-correct g D [])))) 0
    where
    ≡⇒≈ : ∀ {p q} → p ≡ q → p ≈ₚ q
    ≡⇒≈ refl = ≈-refl

  1ₖ≢0ₖ : 1ₖ ≢ 0ₖ
  1ₖ≢0ₖ eq = 1≢0 (ι-zero 1# eq)

  ι-0 : ι 0# ≡ 0ₖ
  ι-0 = norm-cong (const 0#) [] (coeffs λ { zero → refl ; (suc k) → refl })

  ι-+ : ∀ c d → ι (c + d) ≡ ι c +ₖ ι d
  ι-+ c d = norm-+ (const c) (const d)

  ι-* : ∀ c d → ι (c * d) ≡ ι c *ₖ ι d
  ι-* c d = trans (norm-cong (const (c * d)) (const c *ₚ const d)
      (coeffs λ { zero → sym (+-identityʳ (c * d)) ; (suc k) → refl }))
    (norm-* (const c) (const d))

  open CommutativeRing K using () renaming (*-monoid to *-monoidₖ; semiring to semiringₖ)
  open import Algebra.Properties.Semiring.Exp semiringₖ using (_^_; ^-assocʳ; ^-homo-*)
  import Algebra.Properties.Semiring.Mult semiringₖ as MultK
  import Algebra.Frobenius K as Frob
  open import Data.Nat.Primality using (prime[2]; prime⇒nonZero; Prime; euclidsLemma; ¬prime[1])
  open import Data.Nat.Divisibility using (∣1⇒≡1)
  import Data.Nat.Primality
  open import Data.Nat.Divisibility using (∣⇒≤)
  open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0)
  open import Relation.Binary.Definitions using (tri<; tri≈; tri>)


  char-2 : 2 MultK.× 1ₖ ≡ 0ₖ
  char-2 = trans (cong (1ₖ +ₖ_) (CommutativeRing.+-identityʳ K 1ₖ))
    (trans (sym (ι-+ 1# 1#)) (trans (cong ι char2) ι-0))

  open Frob.Characteristic prime[2] char-2 using (horner; frobenius-root)

  fixed : ∀ cs → All (λ c → c ^ 2 ≡ c) (map ι cs)
  fixed [] = []
  fixed (c ∷ cs) = trans (cong (ι c *ₖ_) (CommutativeRing.*-identityʳ K (ι c)))
    (trans (sym (ι-* c c)) (cong ι (idem c))) ∷ fixed cs

  horner-eval : ∀ cs x → horner cs x ≡ PK.eval cs x
  horner-eval [] x = refl
  horner-eval (c ∷ cs) x = cong (λ v → c +ₖ (x *ₖ v)) (horner-eval cs x)

  g-zero : norm g ≡ 0ₖ
  g-zero = CQ.norm-unique g D (mod-trans (≈⇒≈[] (≈-sym (*-identityˡ g))) (multiple-zero (const 1#)))

  -- α^(2^i) is a root of g for every i.
  conjugate : ℕ → Elem
  conjugate i = α ^ (2 ℕ.^ i)

  conjugate-root : ∀ i → PK.eval (map ι g) (conjugate i) ≡ 0ₖ
  conjugate-root i = trans (sym (horner-eval (map ι g) (conjugate i))) (go i)
    where
    go : ∀ i → horner (map ι g) (conjugate i) ≡ 0ₖ
    go zero = trans (cong (horner (map ι g)) (CommutativeRing.*-identityʳ K α))
      (trans (horner-eval (map ι g) α) (trans (evaluate g) g-zero))
    go (suc i) = trans (cong (horner (map ι g)) (trans (cong (α ^_) (ℕP.*-comm 2 (2 ℕ.^ i))) (sym (^-assocʳ α (2 ℕ.^ i) 2))))
      (frobenius-root (map ι g) (fixed g) (conjugate i) (go i))

  ----------------------------------------------------------------------
  -- g divides Φₙ for an odd prime n.

  module Over (n : ℕ) (g∣Φ : g ∣ Φ n) (prime : Data.Nat.Primality.Prime n) (m : ℕ) (odd : n ≡ suc (2 ℕ.* m)) where
    module KR = CommutativeRing K
    open KR using () renaming (-_ to −ₖ_)
    open import Ring.IntegerSolver K using (solve; _:=_; _:+_; _:*_; :-_)
    import Algebra.Properties.Ring (CommutativeRing.ring K) as RingK
    import Order.Period *-monoidₖ as Ord

    -- Φₖ(x), kept opaque so that proofs use only its recursion.
    opaque
      sum : Elem → ℕ → Elem
      sum x k = PK.eval (map ι (Φ k)) x

      sum-zero : ∀ x → sum x 0 ≡ 0ₖ
      sum-zero x = refl

      sum-suc : ∀ x k → sum x (suc k) ≡ 1ₖ +ₖ (x *ₖ sum x k)
      sum-suc x k = refl

      sum-α : ∀ k → sum α k ≡ norm (Φ k)
      sum-α k = evaluate (Φ k)

    Φ-zero : sum α n ≡ 0ₖ
    Φ-zero = trans (sum-α n) (CQ.norm-unique g D
      (mod-trans (≈⇒≈[] (_∣_.equation g∣Φ)) (multiple-zero (_∣_.quotient g∣Φ))))

    -- (α − 1)·Φₖ(α) = αᵏ − 1.
    geometric : ∀ k → (α +ₖ (−ₖ 1ₖ)) *ₖ sum α k ≡ α ^ k +ₖ (−ₖ 1ₖ)
    geometric zero = trans (cong ((α +ₖ (−ₖ 1ₖ)) *ₖ_) (sum-zero α)) (trans (KR.zeroʳ (α +ₖ (−ₖ 1ₖ))) (sym (KR.-‿inverseʳ 1ₖ)))
    geometric (suc k) = trans (cong ((α +ₖ (−ₖ 1ₖ)) *ₖ_) (sum-suc α k)) (
      trans (KR.distribˡ (α +ₖ (−ₖ 1ₖ)) 1ₖ (α *ₖ sum α k))
      (trans (cong₂ _+ₖ_ (KR.*-identityʳ (α +ₖ (−ₖ 1ₖ))) (trans (sym (KR.*-assoc (α +ₖ (−ₖ 1ₖ)) α (sum α k))) (trans (cong (_*ₖ sum α k) (KR.*-comm (α +ₖ (−ₖ 1ₖ)) α))
        (trans (KR.*-assoc α (α +ₖ (−ₖ 1ₖ)) (sum α k)) (cong (α *ₖ_) (geometric k))))))
      (trans (cong ((α +ₖ (−ₖ 1ₖ)) +ₖ_) (trans (KR.distribˡ α (α ^ k) (−ₖ 1ₖ)) (cong (α *ₖ (α ^ k) +ₖ_) (trans (sym (RingK.-‿distribʳ-* α 1ₖ)) (cong −ₖ_ (KR.*-identityʳ α))))))
        (solve 3 (λ a q o → (a :+ (:- o)) :+ (q :+ (:- a)) := q :+ (:- o)) refl α (α *ₖ (α ^ k)) 1ₖ))))

    αⁿ : α ^ n ≡ 1ₖ
    αⁿ = trans (sym (KR.+-identityʳ (α ^ n))) (trans (cong (α ^ n +ₖ_) (sym (KR.-‿inverseˡ 1ₖ)))
      (trans (sym (KR.+-assoc (α ^ n) (−ₖ 1ₖ) 1ₖ)) (trans (cong (_+ₖ 1ₖ) (trans (sym (geometric n)) (trans (cong ((α +ₖ (−ₖ 1ₖ)) *ₖ_) Φ-zero) (KR.zeroʳ (α +ₖ (−ₖ 1ₖ))))))
        (KR.+-identityˡ 1ₖ))))

    -- Φₙ(1) = n·1 = 1 for odd n.
    two : 1ₖ +ₖ 1ₖ ≡ 0ₖ
    two = trans (sym (ι-+ 1# 1#)) (trans (cong ι char2) ι-0)

    alternate : ∀ k → sum 1ₖ (suc (suc k)) ≡ sum 1ₖ k
    alternate k = trans (sum-suc 1ₖ (suc k)) (trans (cong (λ v → 1ₖ +ₖ (1ₖ *ₖ v)) (sum-suc 1ₖ k))
      (trans (cong (1ₖ +ₖ_) (trans (KR.*-identityˡ (1ₖ +ₖ (1ₖ *ₖ sum 1ₖ k))) (cong (1ₖ +ₖ_) (KR.*-identityˡ (sum 1ₖ k)))))
      (trans (sym (KR.+-assoc 1ₖ 1ₖ (sum 1ₖ k))) (trans (cong (_+ₖ sum 1ₖ k) two) (KR.+-identityˡ (sum 1ₖ k))))))

    odd-sum : ∀ j → sum 1ₖ (suc (2 ℕ.* j)) ≡ 1ₖ
    odd-sum zero = trans (sum-suc 1ₖ 0) (trans (cong (λ v → 1ₖ +ₖ (1ₖ *ₖ v)) (sum-zero 1ₖ))
      (trans (cong (1ₖ +ₖ_) (KR.zeroʳ 1ₖ)) (KR.+-identityʳ 1ₖ)))
    odd-sum (suc j) = trans (cong (λ k → sum 1ₖ (suc k)) (ℕP.*-suc 2 j))
      (trans (alternate (suc (2 ℕ.* j))) (odd-sum j))

    α≢1 : α ≢ 1ₖ
    α≢1 eq = 1ₖ≢0ₖ (trans (sym (trans (cong (sum 1ₖ) odd) (odd-sum m)))
      (trans (cong (λ x → sum x n) (sym eq)) Φ-zero))

    -- α has multiplicative order n.
    pow : ∀ k → α ^ k ≡ α Ord.^ k
    pow zero = refl
    pow (suc k) = cong (α *ₖ_) (pow k)

    period-n : Ord.Period α n
    period-n = trans (sym (pow n)) αⁿ

    order : ∀ r → 0 < r → r < n → ¬ Ord.Period α r
    order r 0<r r<n = Ord.prime-power-minimal α n prime 0
      (subst (Ord.Period α) (sym (ℕP.*-identityʳ n)) period-n)
      (λ p → α≢1 (trans (sym (KR.*-identityʳ α)) p)) r 0<r (subst (r <_) (sym (ℕP.*-identityʳ n)) r<n)

    -- Every period is a multiple of n.
    multiple : ∀ k → Ord.Period α k → n ∣ℕ k
    multiple k pk with ℕP.<-cmp (gcd k n) n
    ... | tri≈ _ eq _ = subst (_∣ℕ k) eq (gcd[m,n]∣m k n)
    ... | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt (∣⇒≤ ⦃ prime⇒nonZero prime ⦄ (gcd[m,n]∣n k n)))
    ... | tri< lt _ _ = ⊥-elim (order (gcd k n) (ℕP.n≢0⇒n>0 (gcd[m,n]≢0 k n (inj₂ (≢-nonZero⁻¹ n ⦃ prime⇒nonZero prime ⦄))))
          lt (Ord.period-gcd α k n pk period-n))

    -- Powers of α are nonzero, and nonzero factors cancel.
    module F = CQ.Field g D I

    integralₖ : ∀ {a b} → a ≢ 0ₖ → b ≢ 0ₖ → a *ₖ b ≢ 0ₖ
    integralₖ {a} {b} a≢0 b≢0 ab = b≢0 (trans (sym (KR.*-identityˡ b)) (trans (cong (_*ₖ b) (sym ay))
      (trans (cong (_*ₖ b) (KR.*-comm a y)) (trans (KR.*-assoc y a b) (trans (cong (y *ₖ_) ab) (KR.zeroʳ y))))))
      where
      y = proj₁ (F.inverseₖ a a≢0)
      ay = proj₂ (F.inverseₖ a a≢0)

    cancelₖ : ∀ x {u v} → x ≢ 0ₖ → x *ₖ u ≡ x *ₖ v → u ≡ v
    cancelₖ x {u} {v} x≢0 eq = trans (sym (back u)) (trans (cong (y *ₖ_) eq) (back v))
      where
      y = proj₁ (F.inverseₖ x x≢0)
      xy = proj₂ (F.inverseₖ x x≢0)
      back : ∀ w → y *ₖ (x *ₖ w) ≡ w
      back w = trans (sym (KR.*-assoc y x w)) (trans (cong (_*ₖ w) (trans (KR.*-comm y x) xy)) (KR.*-identityˡ w))

    α≢0 : α ≢ 0ₖ
    α≢0 z = 1ₖ≢0ₖ (trans (sym αⁿ) (trans (cong (_^ n) z)
      (subst (λ k → 0ₖ ^ k ≡ 0ₖ) (sym odd) (KR.zeroˡ (0ₖ ^ (2 ℕ.* m))))))

    pow≢0 : ∀ k → α ^ k ≢ 0ₖ
    pow≢0 zero = 1ₖ≢0ₖ
    pow≢0 (suc k) = integralₖ α≢0 (pow≢0 k)

    -- 2 has order n − 1 modulo n.
    module Ordered (order2 : ∀ r → 0 < r → r < n ∸ 1 → ¬ (n ∣ℕ (2 ℕ.^ r ∸ 1))) where

      -- n is an odd prime, so it divides no power of 2.
      odd-power : ∀ i → ¬ (n ∣ℕ 2 ℕ.^ i)
      odd-power zero d = ¬prime[1] (subst Prime (∣1⇒≡1 d) prime)
      odd-power (suc i) d with euclidsLemma 2 (2 ℕ.^ i) prime d
      ... | inj₂ d′ = odd-power i d′
      ... | inj₁ d₂ = ¬prime[1] (subst Prime (trans odd (cong suc (m≡0 {m} (∣⇒≤ (subst (_∣ℕ 2) odd d₂))))) prime)
        where
        m≡0 : ∀ {m} → suc (2 ℕ.* m) ≤ 2 → 2 ℕ.* m ≡ 0
        m≡0 {zero} _ = refl
        m≡0 {suc m} (s≤s (s≤s le)) = ⊥-elim (absurd (subst (_≤ 0) (ℕP.+-suc m (m ℕ.+ 0)) le))
          where
          absurd : ∀ {k} → ¬ (suc k ≤ 0)
          absurd ()

      -- The conjugates α^(2^i), i < n − 1, are distinct.
      distinct : ∀ i j → i < j → j < n ∸ 1 → conjugate i ≢ conjugate j
      distinct i j i<j j<n eq = [ odd-power i , order2 k (ℕP.m<n⇒0<n∸m i<j) (ℕP.≤-<-trans (ℕP.m∸n≤m j i) j<n) ]′
          (euclidsLemma (2 ℕ.^ i) (2 ℕ.^ k ∸ 1) prime (multiple d (trans (sym (pow d)) unit)))
        where
        k = j ∸ i
        d = 2 ℕ.^ i ℕ.* (2 ℕ.^ k ∸ 1)
        one≤ : 1 ≤ 2 ℕ.^ k
        one≤ = ℕP.n≢0⇒n>0 (ℕ.≢-nonZero⁻¹ (2 ℕ.^ k) ⦃ ℕP.m^n≢0 2 k ⦄)
        split-j : 2 ℕ.^ j ≡ 2 ℕ.^ i ℕ.+ d
        split-j = trans (cong (2 ℕ.^_) (sym (ℕP.m+[n∸m]≡n (ℕP.<⇒≤ i<j)))) (trans (ℕP.^-distribˡ-+-* 2 i k)
          (trans (cong (2 ℕ.^ i ℕ.*_) (sym (ℕP.m+[n∸m]≡n one≤))) (trans (ℕP.*-distribˡ-+ (2 ℕ.^ i) 1 (2 ℕ.^ k ∸ 1))
            (cong (ℕ._+ d) (ℕP.*-identityʳ (2 ℕ.^ i))))))
        step₁ : conjugate i *ₖ 1ₖ ≡ conjugate i
        step₁ = KR.*-identityʳ (conjugate i)
        step₂ : conjugate j ≡ α ^ (2 ℕ.^ i ℕ.+ d)
        step₂ = cong (α ^_) split-j
        step₃ : α ^ (2 ℕ.^ i ℕ.+ d) ≡ conjugate i *ₖ α ^ d
        step₃ = ^-homo-* α (2 ℕ.^ i) d
        chain : conjugate i *ₖ 1ₖ ≡ conjugate i *ₖ α ^ d
        chain = trans step₁ (trans eq (trans step₂ step₃))
        unit : α ^ d ≡ 1ₖ
        unit = sym (cancelₖ (conjugate i) {1ₖ} {α ^ d} (pow≢0 (2 ℕ.^ i)) chain)

      conjugates : List Elem
      conjugates = L.tabulate {n = n ∸ 1} (λ i → conjugate (Fin.toℕ i))

      coeff-ι : ∀ p k → PK.coeff (map ι p) k ≡ ι (coeff p k)
      coeff-ι [] k = sym ι-0
      coeff-ι (c ∷ p) zero = refl
      coeff-ι (c ∷ p) (suc k) = coeff-ι p k

      module DK = Algebra.Polynomial.Degree (CQ.isCommutativeRing g D) (CQ._≟ₖ_ g D)
      module RK = Algebra.Polynomial.Roots (CQ.isCommutativeRing g D) (CQ._≟ₖ_ g D)

      degreeₖ : DK.Degree (map ι g) (suc e)
      degreeₖ = DK.degree-at (λ z → leading D (ι-zero (coeff g (suc e)) (trans (sym (coeff-ι g (suc e))) z)))
        (λ k lt → trans (coeff-ι g k) (trans (cong ι (above D k lt)) ι-0))

      lower : n ∸ 1 ≤ suc e
      lower = subst (_≤ suc e) (LP.length-tabulate (λ i → conjugate (Fin.toℕ i)))
        (RK.Domain.roots-bound 1ₖ≢0ₖ integralₖ conjugates degreeₖ
          (AllPairsP.tabulate⁺-< (λ {i} {j} i<j → distinct (Fin.toℕ i) (Fin.toℕ j) i<j (FinP.toℕ<n j)))
          (AllP.tabulate⁺ (λ i → conjugate-root (Fin.toℕ i))))

      Φ-degreeₙ : Degree (Φ n) (n ∸ 1)
      Φ-degreeₙ = subst (λ x → Degree (Φ x) (x ∸ 1)) (sym odd) (Φ-degree (2 ℕ.* m))

      upper : suc e ≤ n ∸ 1
      upper = divisor-degree g∣Φ D Φ-degreeₙ

      -- Every irreducible factor of Φₙ has degree n − 1.
      factor-degree : suc e ≡ n ∸ 1
      factor-degree = ℕP.≤-antisym upper lower

------------------------------------------------------------------------
-- The theorem.

irreducible : ∀ n m → n ≡ suc (2 ℕ.* m) → Data.Nat.Primality.Prime n →
  (∀ r → 0 < r → r < n ∸ 1 → ¬ (n ∣ℕ (2 ℕ.^ r ∸ 1))) → Irreducible (Φ n) (n ∸ 2)
irreducible zero m odd prime order2 = ⊥-elim (Data.Nat.Primality.¬prime[0] prime)
irreducible (suc zero) m odd prime order2 = ⊥-elim (Data.Nat.Primality.¬prime[1] prime)
irreducible (suc (suc k)) m odd prime order2 = record { f-degree = Φ-degreeₙ′ ; divisors = divisors }
  where
  n = suc (suc k)
  Φ-degreeₙ′ : Degree (Φ n) (suc k)
  Φ-degreeₙ′ = Φ-degree (suc k)
  divisors : ∀ {h j} → h ∣ Φ n → Degree h j → j ≡ 0 ⊎ j ≡ suc k
  divisors {h} {zero} h∣Φ Dh = inj₁ refl
  divisors {h} {suc j} h∣Φ Dh = inj₂ (ℕP.≤-antisym (divisor-degree h∣Φ Dh Φ-degreeₙ′)
    (subst (_≤ suc j) (Factor.Over.Ordered.factor-degree G Ig n (∣-trans G∣h h∣Φ) prime m odd order2)
      (divisor-degree G∣h (Irreducible.f-degree Ig) Dh)))
    where
    IF = irreducible-factor h j Dh
    G = IrreducibleFactor.g IF
    Ig = IrreducibleFactor.irreducible IF
    G∣h = IrreducibleFactor.divides-f IF
