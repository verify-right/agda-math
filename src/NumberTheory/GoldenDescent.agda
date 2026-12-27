{-# OPTIONS --safe --without-K #-}
-- Infinite descent on admissible elements of ℤ[φ] (φ² = φ + 1).
--
-- x = u + vφ is admissible when
--   * im x = v > 0 and 25 ∣ im x,
--   * 5·im x is coprime to N x,
--   * N x is a fifth power,
--   * 5ᵉ·im x is a fifth power for some e.
-- `no-admissible` shows that no element is admissible.
--
-- Step.  `GoldenFifthPower.extract` gives x = y⁵ with y = u + vφ, and
-- im x = 5v·Q with Q = Q y = N (next y) (`GoldenFifthPowerIdentities`).
-- Then v > 0, v² < im x (from 5v⁴ ≤ 16Q), 5v is coprime to Q (because
-- Q = (N y)² + (…)·5v and 5v is coprime to N y), 5 ∣ v, and next y is
-- admissible: Q and 5ᵉ⁺¹v are coprime factors of the fifth power 5ᵉ·5v·Q,
-- hence fifth powers by `integer-coprime-odd-power`.  The recursion is
-- well-founded on im x ∈ ℕ (`<-rec`); no minimal solution is formed.
--
-- This is `Admissible`, `decrease`, `quartic_coprime`, `advance` and
-- `no_admissible` of `GoldenFive.lean` (FLT Short project, Lean 4 / Mathlib).
-- We have not compiled the Lean file.
module NumberTheory.GoldenDescent where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; _-_; _<_; +<+)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong)
open import Algebra.GoldenInteger using (G; ring)
open import Algebra.GoldenEuclid using (N; N-mul)
import Algebra.GoldenUnitRoot as UR
import Algebra.CoprimePower ring as CPG
import Algebra.CoprimePower ZP.+-*-commutativeRing as CPZ
open import Algebra.CoprimePowerInteger using (cancelZ; integer-coprime-odd-power)
open import NumberTheory.GoldenFifthPowerIdentities using (Q; next; N-next; im-pow5; Q-quartic; Q-bound; Q-nonneg)
open import NumberTheory.GoldenFifthPower using (extract; div5)
open import NumberTheory.GoldenDescentLemmas using (decrease-ℕ)

record Admissible (x : G) : Set where
  field
    pos    : + 0 < proj₂ x
    deep   : Σ ℤ λ k → proj₂ x ≡ (+ 25) * k
    cop    : CPZ.Coprime ((+ 5) * proj₂ x) (N x)
    first  : Σ ℤ λ s → N x ≡ CPZ.pow s 5
    second : Σ ℕ λ e → Σ ℤ λ w → CPZ.pow (+ 5) e * proj₂ x ≡ CPZ.pow w 5
open Admissible

------------------------------------------------------------------------
-- Norms of powers

norm-pow : ∀ y n → N (CPG.pow y n) ≡ CPZ.pow (N y) n
norm-pow y zero = refl
norm-pow y (suc n) = trans (N-mul y (CPG.pow y n)) (cong (N y *_) (norm-pow y n))

------------------------------------------------------------------------
-- Coprimality of 5v and Q

private
  cop-a : ∀ s t v q P → s * ((+ 5) * (((+ 5) * v) * q)) + t * P ≡ (s * ((+ 5) * q)) * ((+ 5) * v) + t * P
  cop-a = solve-∀
  cop-b : ∀ s t a n P → s * a + t * (n * P) ≡ s * a + (t * P) * n
  cop-b = solve-∀
  cop-d : ∀ s t a b k → (s - t * k) * a + t * (b + k * a) ≡ s * a + t * b
  cop-d = solve-∀

-- a is coprime to n⁵ implies a is coprime to n.
cop-root : ∀ a n → CPZ.Coprime a (CPZ.pow n 5) → CPZ.Coprime a n
cop-root a n (s , t , e) = s , t * CPZ.pow n 4 , trans (sym (cop-b s t a n (CPZ.pow n 4))) e

-- a is coprime to b implies a is coprime to b + k·a.
cop-shift : ∀ a b k → CPZ.Coprime a b → CPZ.Coprime a (b + k * a)
cop-shift a b k (s , t , e) = (s - t * k) , t , trans (cop-d s t a b k) e

-- 5v is coprime to Q y, given that 5·im(y⁵) is coprime to N(y⁵).
cop-Q : ∀ u v → CPZ.Coprime ((+ 5) * (((+ 5) * v) * Q u v)) (CPZ.pow (N (u , v)) 5) → CPZ.Coprime ((+ 5) * v) (Q u v)
cop-Q u v (s , t , e) = P.subst (CPZ.Coprime ((+ 5) * v)) (sym (Q-quartic u v)) c3
  where
  c0 : CPZ.Coprime ((+ 5) * v) (CPZ.pow (N (u , v)) 5)
  c0 = s * ((+ 5) * Q u v) , t , trans (sym (cop-a s t v (Q u v) (CPZ.pow (N (u , v)) 5))) e
  c1 : CPZ.Coprime ((+ 5) * v) (N (u , v))
  c1 = cop-root _ _ c0
  c3 : CPZ.Coprime ((+ 5) * v) (N (u , v) * N (u , v) + (u * v * (u + v)) * ((+ 5) * v))
  c3 = cop-shift ((+ 5) * v) (N (u , v) * N (u , v)) (u * v * (u + v)) (CPZ.coprime-* c1 c1)

private
  cop-5 : ∀ s t v q → (s * v) * (+ 5) + t * q ≡ s * ((+ 5) * v) + t * q
  cop-5 = solve-∀
  cop-v : ∀ s t v q → (s * (+ 5)) * v + t * q ≡ s * ((+ 5) * v) + t * q
  cop-v = solve-∀

-- 5v coprime to q gives 5 coprime to q and v coprime to q.
cop-5-of : ∀ v q → CPZ.Coprime ((+ 5) * v) q → CPZ.Coprime (+ 5) q
cop-5-of v q (s , t , e) = s * v , t , trans (cop-5 s t v q) e

cop-v-of : ∀ v q → CPZ.Coprime ((+ 5) * v) q → CPZ.Coprime v q
cop-v-of v q (s , t , e) = s * (+ 5) , t , trans (cop-v s t v q) e

-- 5v² coprime to q.
cop-5vv : ∀ v q → CPZ.Coprime ((+ 5) * v) q → CPZ.Coprime ((+ 5) * (v * v)) q
cop-5vv v q c = P.subst (λ a → CPZ.Coprime a q) (ZP.*-assoc (+ 5) v v)
  (CPZ.coprime-sym (CPZ.coprime-* (CPZ.coprime-sym c) (CPZ.coprime-sym (cop-v-of v q c))))

------------------------------------------------------------------------
-- 5 ∣ v

five-div : ∀ v q k → CPZ.Coprime ((+ 5) * v) q → ((+ 5) * v) * q ≡ (+ 25) * k → Σ ℤ λ m → v ≡ (+ 5) * m
five-div v q k c e = (s * v + t * k) , div5 s t q v k e5 vq
  where
  s t : ℤ
  s = proj₁ (cop-5-of v q c)
  t = proj₁ (proj₂ (cop-5-of v q c))
  e5 : s * (+ 5) + t * q ≡ + 1
  e5 = proj₂ (proj₂ (cop-5-of v q c))
  r1 : ∀ v q → (+ 5) * (v * q) ≡ ((+ 5) * v) * q
  r1 = solve-∀
  r2 : ∀ k → (+ 25) * k ≡ (+ 5) * ((+ 5) * k)
  r2 = solve-∀
  vq : v * q ≡ (+ 5) * k
  vq = cancelZ {+ 5} (λ ()) (trans (r1 v q) (trans e (r2 k)))

------------------------------------------------------------------------
-- Fifth powers: 5ᵉ⁺¹v and Q

private
  fifth-prod : ∀ P v q → ((+ 5) * P) * v * q ≡ P * (((+ 5) * v) * q)
  fifth-prod = solve-∀

fifth : ∀ v q e w → CPZ.Coprime ((+ 5) * v) q → CPZ.pow (+ 5) e * (((+ 5) * v) * q) ≡ CPZ.pow w 5 →
        (Σ ℤ λ t → CPZ.pow (+ 5) (suc e) * v ≡ CPZ.pow t 5) × (Σ ℤ λ s → q ≡ CPZ.pow s 5)
fifth v q e w c h = integer-coprime-odd-power _ q w 2 cq ab
  where
  cq : CPZ.Coprime (CPZ.pow (+ 5) (suc e) * v) q
  cq = CPZ.coprime-sym (CPZ.coprime-* (CPZ.coprime-pow (suc e) (CPZ.coprime-sym (cop-5-of v q c)))
                                      (CPZ.coprime-sym (cop-v-of v q c)))
  ab : (CPZ.pow (+ 5) (suc e) * v) * q ≡ CPZ.pow w 5
  ab = trans (fifth-prod (CPZ.pow (+ 5) e) v q) h

------------------------------------------------------------------------
-- Signs and natural-number coordinates

private
  pw : ∀ a b → (+ a) * (+ b) ≡ + (a ℕ.* b)
  pw a b = sym (ZP.pos-* a b)

  unpos : ∀ {a b} → + a ℤ.≤ + b → a ℕ.≤ b
  unpos (ℤ.+≤+ p) = p

  sq4 : ∀ k → ((+ k) * (+ k)) * ((+ k) * (+ k)) ≡ + ((k ℕ.* k) ℕ.* (k ℕ.* k))
  sq4 k = trans (P.cong₂ _*_ (pw k k) (pw k k)) (pw (k ℕ.* k) (k ℕ.* k))

  split : ∀ v q → + 0 ℤ.≤ q → + 0 < ((+ 5) * v) * q →
          Σ ℕ λ k → Σ ℕ λ m → v ≡ + k × q ≡ + m × 0 ℕ.< k × 0 ℕ.< m
  split (+ zero) q _ h = ⊥-elim (ZP.<-irrefl refl (P.subst (+ 0 <_) (trans (cong (_* q) (ZP.*-zeroʳ (+ 5))) (ZP.*-zeroˡ q)) h))
  split (+ suc a) (+ zero) _ h = ⊥-elim (ZP.<-irrefl refl (P.subst (+ 0 <_) (ZP.*-zeroʳ ((+ 5) * (+ suc a))) h))
  split (+ suc a) (+ suc b) _ _ = suc a , suc b , refl , refl , s≤s z≤n , s≤s z≤n
  split -[1+ a ] (+ zero) _ h = ⊥-elim (ZP.<-irrefl refl (P.subst (+ 0 <_) (ZP.*-zeroʳ ((+ 5) * -[1+ a ])) h))
  split -[1+ a ] (+ suc b) _ ()
  split v -[1+ b ] ()

  pos-sq : ∀ k → 0 ℕ.< k → + 0 < (+ k) * (+ k)
  pos-sq (suc j) _ = +<+ (s≤s z≤n)

  to-ℕ-bound : ∀ k m → (+ 5) * (((+ k) * (+ k)) * ((+ k) * (+ k))) ℤ.≤ (+ 16) * (+ m) →
               5 ℕ.* ((k ℕ.* k) ℕ.* (k ℕ.* k)) ℕ.≤ 16 ℕ.* m
  to-ℕ-bound k m h = unpos (P.subst₂ ℤ._≤_ (trans (cong ((+ 5) *_) (sq4 k)) (pw 5 ((k ℕ.* k) ℕ.* (k ℕ.* k)))) (pw 16 m) h)

  sq25 : ∀ m → ((+ 5) * m) * ((+ 5) * m) ≡ (+ 25) * (m * m)
  sq25 = solve-∀

  r25 : ∀ k → (+ 25) * k ≡ (+ 5) * ((+ 5) * k)
  r25 = solve-∀

  sq-rearr : ∀ a v → (a * a) * (v * v) ≡ (a * v) * (a * v)
  sq-rearr = solve-∀

------------------------------------------------------------------------
-- One descent step

advance-y : ∀ u v → Admissible (CPG.pow (u , v) 5) → ∀ n → proj₂ (CPG.pow (u , v) 5) ≡ + n →
            Σ G λ z → Admissible z × Σ ℕ λ a → proj₂ z ≡ + a × a ℕ.< n
advance-y u v A n xn = next (u , v) , Z , k ℕ.* k , vv , lt
  where
  q : ℤ
  q = Q u v
  h-im : proj₂ (CPG.pow (u , v) 5) ≡ ((+ 5) * v) * q
  h-im = im-pow5 u v
  pos0 : + 0 < ((+ 5) * v) * q
  pos0 = P.subst (+ 0 <_) h-im (pos A)
  sp : Σ ℕ λ k → Σ ℕ λ m → v ≡ + k × q ≡ + m × 0 ℕ.< k × 0 ℕ.< m
  sp = split v q (Q-nonneg u v) pos0
  k m : ℕ
  k = proj₁ sp
  m = proj₁ (proj₂ sp)
  vk : v ≡ + k
  vk = proj₁ (proj₂ (proj₂ sp))
  qm : q ≡ + m
  qm = proj₁ (proj₂ (proj₂ (proj₂ sp)))
  k>0 : 0 ℕ.< k
  k>0 = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ sp))))
  c0 : CPZ.Coprime ((+ 5) * (((+ 5) * v) * q)) (CPZ.pow (N (u , v)) 5)
  c0 = P.subst (CPZ.Coprime _) (norm-pow (u , v) 5)
         (P.subst (λ i → CPZ.Coprime ((+ 5) * i) (N (CPG.pow (u , v) 5))) h-im (cop A))
  cQ : CPZ.Coprime ((+ 5) * v) q
  cQ = cop-Q u v c0
  deep0 : Σ ℤ λ k0 → ((+ 5) * v) * q ≡ (+ 25) * k0
  deep0 = proj₁ (deep A) , trans (sym h-im) (proj₂ (deep A))
  m5 : Σ ℤ λ m5 → v ≡ (+ 5) * m5
  m5 = five-div v q (proj₁ deep0) cQ (proj₂ deep0)
  e : ℕ
  e = proj₁ (second A)
  w : ℤ
  w = proj₁ (proj₂ (second A))
  sec0 : CPZ.pow (+ 5) e * (((+ 5) * v) * q) ≡ CPZ.pow w 5
  sec0 = trans (cong (CPZ.pow (+ 5) e *_) (sym h-im)) (proj₂ (proj₂ (second A)))
  fp : (Σ ℤ λ t → CPZ.pow (+ 5) (suc e) * v ≡ CPZ.pow t 5) × (Σ ℤ λ s → q ≡ CPZ.pow s 5)
  fp = fifth v q e w cQ sec0
  t : ℤ
  t = proj₁ (proj₁ fp)
  ht : CPZ.pow (+ 5) (suc e) * v ≡ CPZ.pow t 5
  ht = proj₂ (proj₁ fp)
  Z : Admissible (next (u , v))
  Z = record
    { pos = P.subst (+ 0 <_) (sym (P.cong₂ _*_ vk vk)) (pos-sq k k>0)
    ; deep = proj₁ m5 * proj₁ m5 , trans (P.cong₂ _*_ (proj₂ m5) (proj₂ m5)) (sq25 (proj₁ m5))
    ; cop = P.subst (CPZ.Coprime ((+ 5) * (v ℤ.* v))) (sym (N-next u v)) (cop-5vv v q cQ)
    ; first = proj₁ (proj₂ fp) , trans (N-next u v) (proj₂ (proj₂ fp))
    ; second = (suc e ℕ.+ suc e) , t ℤ.* t ,
        trans (cong (_* (v ℤ.* v)) (CPZ.pow-+ (+ 5) (suc e) (suc e)))
          (trans (sq-rearr (CPZ.pow (+ 5) (suc e)) v)
            (trans (P.cong₂ _*_ ht ht) (sym (CPZ.pow-* t t 5))))
    }
  vv : v ℤ.* v ≡ + (k ℕ.* k)
  vv = trans (P.cong₂ _*_ vk vk) (pw k k)
  nq : n ≡ (5 ℕ.* k) ℕ.* m
  nq = cong ℤ.∣_∣ (trans (sym xn) (trans h-im
         (trans (P.cong₂ _*_ (cong ((+ 5) *_) vk) qm) (trans (cong (_* + m) (pw 5 k)) (pw (5 ℕ.* k) m)))))
  bnd : 5 ℕ.* ((k ℕ.* k) ℕ.* (k ℕ.* k)) ℕ.≤ 16 ℕ.* m
  bnd = to-ℕ-bound k m (P.subst (λ z → (+ 5) * ((z * z) * (z * z)) ℤ.≤ (+ 16) * (+ m)) vk
          (P.subst (λ z → (+ 5) * ((v * v) * (v * v)) ℤ.≤ (+ 16) * z) qm (Q-bound u v)))
  lt : k ℕ.* k ℕ.< n
  lt = P.subst (k ℕ.* k ℕ.<_) (sym nq) (decrease-ℕ k m k>0 bnd)

------------------------------------------------------------------------
-- Descent

root : ∀ x → Admissible x → Σ G λ y → x ≡ CPG.pow y 5
root x A = extract x (proj₁ (first A))
  ((+ 5) * proj₁ (deep A) , trans (proj₂ (deep A)) (r25 (proj₁ (deep A))))
  (proj₂ (first A)) (cop A)

advance : ∀ x → Admissible x → ∀ n → proj₂ x ≡ + n →
          Σ G λ z → Admissible z × Σ ℕ λ a → proj₂ z ≡ + a × a ℕ.< n
advance x A n xn = go x (root x A) A n xn
  where
  go : ∀ x → (Σ G λ y → x ≡ CPG.pow y 5) → Admissible x → ∀ n → proj₂ x ≡ + n →
       Σ G λ z → Admissible z × Σ ℕ λ a → proj₂ z ≡ + a × a ℕ.< n
  go x ((u , v) , refl) A n xn = advance-y u v A n xn

private
  nat-of : ∀ i → + 0 < i → Σ ℕ λ n → i ≡ + n
  nat-of (+ n) _ = n , refl

-- No element of ℤ[φ] is admissible.
no-admissible : ∀ x → ¬ Admissible x
no-admissible x A = <-rec (λ n → ∀ x → proj₂ x ≡ + n → Admissible x → ⊥) step
  (proj₁ (nat-of (proj₂ x) (pos A))) x (proj₂ (nat-of (proj₂ x) (pos A))) A
  where
  use : ∀ {n} → (∀ {a} → a ℕ.< n → ∀ z → proj₂ z ≡ + a → Admissible z → ⊥) →
        (Σ G λ z → Admissible z × Σ ℕ λ a → proj₂ z ≡ + a × a ℕ.< n) → ⊥
  use rec (z , Az , a , za , a<n) = rec a<n z za Az
  step : ∀ n → (∀ {a} → a ℕ.< n → ∀ z → proj₂ z ≡ + a → Admissible z → ⊥) →
         ∀ x → proj₂ x ≡ + n → Admissible x → ⊥
  step n rec x xn A = use rec (advance x A n xn)
