{-# OPTIONS --safe --without-K #-}
-- The number of solutions of A·x ≡ 0 (mod N) for an integer m×n matrix A.
--
-- Over ℤ, U·A·V = D with U, V invertible and D in Smith form
-- (`Integer.Smith`). The same identities hold mod N (`Integer.Modular`),
-- so A and D have kernels of the same size on (ℤ/N)ⁿ
-- (`Matrix.KernelInvariance`). For D = diag(d₁, …, d_r) padded with zeros
-- the kernel is a product: each pivot dᵢ contributes the number of
-- x ∈ ℤ/N with N ∣ dᵢx (`roots`), and each column without pivot
-- contributes N (`kernel-size`, theorem `kernel-count`).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/SharpMinors.lean,
--   `New.Selmer.isLeast_length_matrixKernel` (related result: the kernel
--   length of a matrix over ℤ/pᵏ via the Smith form; here the kernel
--   cardinality of an integer matrix mod any N).
open import Data.Nat.Base as ℕ using (ℕ; NonZero)
module Integer.ModularKernel (N : ℕ) .{{_ : NonZero N}} where

open import Data.Nat.Base using (zero; suc; _^_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; does)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σ; sum-cong-≋ to Σ-cong)
open import Counting.Finite using (Finite; vectors; count; count-cons; count-bijection; does-⇔; indicator; size)

import Integer.Modular N as M
import Integer.Smith as S
import Matrix.Base
import Matrix.Equivalence
module Z = Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
module ZE = Matrix.Equivalence ZP.+-*-commutativeRing
open import Matrix.Base (CommutativeRing.semiring M.ring) renaming (sum to ∑; sum-cong-≋ to ∑-cong)
open import Matrix.Equivalence M.ring using (Invertible)
open import Matrix.Corner M.ring using (corner)
import Matrix.Corner ZP.+-*-commutativeRing as ZC
open import Matrix.KernelInvariance M.ring using (FiniteRing)
import Matrix.KernelInvariance M.ring as KI

finite : FiniteRing
finite = record
  { N = N ; decode = M.decode ; encode = M.encode
  ; decode-encode = M.decode-encode ; encode-decode = M.encode-decode ; encode-cong = M.encode-cong }

open M using (_≈_; lift; ≈-refl; ≈-sym; ≈-trans)
open CommutativeRing M.ring using (setoid; zeroˡ; +-identityˡ; +-identityʳ) renaming (+-cong to ⊕-cong)

Kernel : ∀ {m n} → Matrix m n → Vec (Fin N) n → Set
Kernel = KI.Kernel finite

kernel? : ∀ {m n} (A : Matrix m n) → ∀ v → Dec (Kernel A v)
kernel? = KI.kernel? finite

column : ∀ {n} → Vec (Fin N) n → Matrix n 1
column = KI.column finite

-- Number of x ∈ ℤ/N with N ∣ c·x.
roots : ℤ → ℕ
roots c = Σ {N} (λ x → indicator (does (M.encode (c ℤ.* M.decode x) Data.Fin.Properties.≟ M.encode (+ 0))))
  where import Data.Fin.Properties

-- Kernel size of a matrix in Smith form.
kernel-size : ∀ {m n} {D : Z.Matrix m n} → S.Smith D → ℕ
kernel-size {n = n} (S.no-rows _) = N ^ n
kernel-size (S.no-cols _) = 1
kernel-size {n = n} (S.zeros _ _) = N ^ n
kernel-size (S.pivot d _ _ _ s) = roots (+ suc d) * kernel-size s

------------------------------------------------------------------------
-- Transfer from ℤ

private
  ≋-lift : ∀ {m n} {A B : Matrix m n} → A Z.≋ B → A ≋ B
  ≋-lift e i j = lift (e i j)

  -- The identity matrices of ℤ and ℤ/N agree entrywise.
  I-same : ∀ {n} (i j : Fin n) → Z.I i j ≡ I i j
  I-same zero zero = P.refl
  I-same zero (suc j) = P.refl
  I-same (suc i) zero = P.refl
  I-same (suc i) (suc j) = I-same i j

  identity-lift : ∀ {n} {A : Matrix n n} → A Z.≋ Z.I → A ≋ I
  identity-lift e i j = lift (P.trans (e i j) (I-same i j))

  invertible-lift : ∀ {n} {U : Matrix n n} → ZE.Invertible U → Invertible U
  invertible-lift {U = U} u = record { inverse = ZE.inverse u ; left = identity-lift (ZE.left u) ; right = identity-lift (ZE.right u) }

  -- Counting all vectors.
  count-all : ∀ n {Q : Vec (Fin N) n → Set} (P? : ∀ v → Dec (Q v)) → (∀ v → Q v) → count (vectors N n) P? ≡ N ^ n
  count-all n {Q} P? all = P.trans (Σ-cong {x = λ i → indicator (does (P? (Finite.to (vectors N n) i)))} {y = λ _ → 1} (λ i → one (P? _)))
    (P.trans (sum-ones (size (vectors N n))) (sizes n))
    where
    one : ∀ {v} (d : Dec (Q v)) → indicator (does d) ≡ 1
    one (yes _) = P.refl
    one {v} (no ¬p) = ⊥-elim (¬p (all v))
    sum-ones : ∀ k → Σ {k} (λ _ → 1) ≡ k
    sum-ones zero = P.refl
    sum-ones (suc k) = P.cong suc (sum-ones k)
    sizes : ∀ n → size (vectors N n) ≡ N ^ n
    sizes zero = P.refl
    sizes (suc n) = P.cong (N *_) (sizes n)

  -- Kernels of ≋-equal matrices have the same size.
  count-≋ : ∀ {m n} {A B : Matrix m n} → A ≋ B → count (vectors N n) (kernel? A) ≡ count (vectors N n) (kernel? B)
  count-≋ {A = A} {B} e = count-bijection (vectors N _) (kernel? A) (kernel? B) (λ v → v) (λ v → v) (λ _ → P.refl) (λ _ → P.refl)
    (λ v → does-⇔ (λ k i → P.trans (M.encode-cong (≈-sym (row v i))) (k i)) (λ k i → P.trans (M.encode-cong (row v i)) (k i)) (kernel? A v) (kernel? B v))
    where row : ∀ v i → (A · column v) i zero ≈ (B · column v) i zero
          row v i = ·-cong {A = A} {B} e (≋-refl {A = column v}) i zero

------------------------------------------------------------------------
-- Counting lemmas

private
  Σ-ext : ∀ {k} {f g : Fin k → ℕ} → (∀ i → f i ≡ g i) → Σ {k} f ≡ Σ {k} g
  Σ-ext {f = f} {g} e = Σ-cong {x = f} {y = g} e

  Σ-scaleʳ : ∀ k (f : Fin k → ℕ) c → Σ {k} (λ i → f i * c) ≡ Σ {k} f * c
  Σ-scaleʳ zero f c = P.refl
  Σ-scaleʳ (suc k) f c = P.trans (P.cong (f zero * c ℕ.+_) (Σ-scaleʳ k (λ i → f (suc i)) c)) (P.sym (ℕP.*-distribʳ-+ c (f zero) _))

  indicator-× : ∀ {a b} {A : Set a} {B : Set b} (x : Dec A) (y : Dec B) → indicator (does (x ×? y)) ≡ indicator (does x) * indicator (does y)
  indicator-× (yes _) (yes _) = P.refl
  indicator-× (yes _) (no _) = P.refl
  indicator-× (no _) _ = P.refl

  -- Σ_v [d ∧ Q v] = [d]·Σ_v [Q v].
  count-× : ∀ n {a} {A : Set a} (d : Dec A) {Q : Vec (Fin N) n → Set} (Q? : ∀ v → Dec (Q v)) →
    count (vectors N n) (λ v → d ×? Q? v) ≡ indicator (does d) * count (vectors N n) Q?
  count-× n d Q? = P.trans (Σ-ext {f = λ i → indicator (does (d ×? Q? (to i)))} {g = λ i → indicator (does (Q? (to i))) * indicator (does d)}
      (λ i → P.trans (indicator-× d (Q? (to i))) (ℕP.*-comm (indicator (does d)) _)))
    (P.trans (Σ-scaleʳ (size (vectors N n)) (λ i → indicator (does (Q? (to i)))) (indicator (does d))) (ℕP.*-comm _ (indicator (does d))))
    where to = Finite.to (vectors N n)

------------------------------------------------------------------------
-- Kernels of corner matrices

Root : ℤ → Fin N → Set
Root c x = M.encode (c ℤ.* M.decode x) ≡ M.encode (+ 0)

root? : ∀ c x → Dec (Root c x)
root? c x = M.encode (c ℤ.* M.decode x) Data.Fin.Properties.≟ M.encode (+ 0)
  where import Data.Fin.Properties

private
  ∑-zero : ∀ k (f : Fin k → ℤ) → (∀ l → f l ≈ + 0) → ∑ {k} f ≈ + 0
  ∑-zero k f e = ≈-trans (∑-cong {k} e) (sum-zero k)

  module _ {m n} (c : ℤ) (D : Matrix m n) (x : Fin N) (w : Vec (Fin N) n) where
    top : (corner c D · column (x ∷ w)) zero zero ≈ c ℤ.* M.decode x
    top = ≈-trans (⊕-cong (≈-refl {c ℤ.* M.decode x}) (∑-zero n (λ l → + 0 ℤ.* M.decode (lookup w l)) (λ l → zeroˡ (M.decode (lookup w l))))) (+-identityʳ _)

    below : ∀ i → (corner c D · column (x ∷ w)) (suc i) zero ≈ (D · column w) i zero
    below i = ≈-trans (⊕-cong (zeroˡ (M.decode x)) (≈-refl {(D · column w) i zero})) (+-identityˡ _)

    split : Kernel (corner c D) (x ∷ w) → Root c x × Kernel D w
    split k = P.trans (M.encode-cong (≈-sym top)) (k zero) , λ i → P.trans (M.encode-cong (≈-sym (below i))) (k (suc i))

    join : Root c x × Kernel D w → Kernel (corner c D) (x ∷ w)
    join (r , k) zero = P.trans (M.encode-cong top) r
    join (r , k) (suc i) = P.trans (M.encode-cong (below i)) (k i)

count-corner : ∀ {m n} c (D : Matrix m n) →
  count (vectors N (suc n)) (kernel? (corner c D)) ≡ roots c * count (vectors N n) (kernel? D)
count-corner {n = n} c D = begin
  count (vectors N (suc n)) (kernel? (corner c D))
    ≡⟨ count-cons N n (kernel? (corner c D)) ⟩
  Σ {N} (λ x → count (vectors N n) (λ w → kernel? (corner c D) (x ∷ w)))
    ≡⟨ Σ-ext (λ x → count-bijection (vectors N n) (λ w → kernel? (corner c D) (x ∷ w)) (λ w → root? c x ×? kernel? D w)
         (λ w → w) (λ w → w) (λ _ → P.refl) (λ _ → P.refl)
         (λ w → does-⇔ (split c D x w) (join c D x w) (kernel? (corner c D) (x ∷ w)) (root? c x ×? kernel? D w))) ⟩
  Σ {N} (λ x → count (vectors N n) (λ w → root? c x ×? kernel? D w))
    ≡⟨ Σ-ext (λ x → count-× n (root? c x) (kernel? D)) ⟩
  Σ {N} (λ x → indicator (does (root? c x)) * count (vectors N n) (kernel? D))
    ≡⟨ Σ-scaleʳ N _ _ ⟩
  roots c * count (vectors N n) (kernel? D) ∎
  where open P.≡-Reasoning

------------------------------------------------------------------------
-- Kernel sizes

private
  corner-same : ∀ {m n} c (D : Matrix m n) i j → ZC.corner c D i j ≡ corner c D i j
  corner-same c D zero zero = P.refl
  corner-same c D zero (suc j) = P.refl
  corner-same c D (suc i) zero = P.refl
  corner-same c D (suc i) (suc j) = P.refl

  zero-kernel : ∀ {m n} (v : Vec (Fin N) n) → Kernel (O {m} {n}) v
  zero-kernel {n = n} v i = M.encode-cong (∑-zero n (λ l → + 0 ℤ.* M.decode (lookup v l)) (λ l → zeroˡ (M.decode (lookup v l))))

kernel-size-correct : ∀ {m n} {D : Z.Matrix m n} (s : S.Smith D) → count (vectors N n) (kernel? D) ≡ kernel-size s
kernel-size-correct {n = n} (S.no-rows D) = count-all n (kernel? D) (λ v ())
kernel-size-correct (S.no-cols D) = count-all 0 (kernel? D) (λ { [] i → P.refl })
kernel-size-correct {m} {n} (S.zeros D z) =
  P.trans (count-≋ {B = O} (λ i j → lift (z i j))) (count-all n (kernel? (O {m} {n})) zero-kernel)
kernel-size-correct (S.pivot {n = n} d D′ e _ s) =
  P.trans (count-≋ {B = corner (+ suc d) D′} (λ i j → lift (P.trans (e i j) (corner-same (+ suc d) D′ i j))))
    (P.trans (count-corner (+ suc d) D′) (P.cong (roots (+ suc d) *_) (kernel-size-correct s)))

-- #{x ∈ (ℤ/N)ⁿ : A·x ≡ 0} is the kernel size of the Smith form of A.
kernel-count : ∀ {m n} (A : Z.Matrix m n) → count (vectors N n) (kernel? A) ≡ kernel-size (S.normal (S.smith A))
kernel-count A = begin
  count (vectors N _) (kernel? A)
    ≡⟨ KI.kernel-invariant finite A (invertible-lift (ZE.left-invertible eq)) (invertible-lift (ZE.right-invertible eq)) ⟨
  count (vectors N _) (kernel? (ZE.left-factor eq · A · ZE.right-factor eq))
    ≡⟨ count-≋ (λ i j → lift (ZE.certificate eq i j)) ⟩
  count (vectors N _) (kernel? (S.D (S.smith A)))
    ≡⟨ kernel-size-correct (S.normal (S.smith A)) ⟩
  kernel-size (S.normal (S.smith A)) ∎
  where
  open P.≡-Reasoning
  eq = S.equivalent (S.smith A)

------------------------------------------------------------------------
-- roots d = gcd(d, N)

open import Data.Nat.GCD using (gcd)
open import NumberTheory.LinearRoots using (roots-count)
import NumberTheory.KernelCount as KC
open import Data.Nat.Divisibility using () renaming (_∣_ to _∣ℕ_; _∣?_ to _∣ℕ?_)
open import Data.Integer.Divisibility.Signed using (∣⇒∣ᵤ; ∣ᵤ⇒∣)
open import Data.Fin.Base using (toℕ)

private
  -- Counting from the bottom.
  count-bottom : ∀ n (Q : ℕ → Bool) → KC.count (suc n) Q ≡ indicator (Q 0) ℕ.+ KC.count n (λ x → Q (suc x))
  count-bottom zero Q = ℕP.+-comm 0 _
  count-bottom (suc n) Q = P.trans (P.cong (ℕ._+ indicator (Q (suc n))) (count-bottom n Q)) (ℕP.+-assoc (indicator (Q 0)) _ _)

  Σ-count : ∀ n (Q : ℕ → Bool) → Σ {n} (λ x → indicator (Q (toℕ x))) ≡ KC.count n Q
  Σ-count zero Q = P.refl
  Σ-count (suc n) Q = P.trans (P.cong (indicator (Q 0) ℕ.+_) (Σ-count n (λ x → Q (suc x)))) (P.sym (count-bottom n Q))

  zero-to : ∀ a → M.encode (+ a) ≡ M.encode (+ 0) → N ∣ℕ a
  zero-to a e = P.subst (N ∣ℕ_) (P.cong ℤ.∣_∣ (ZP.+-identityʳ (+ a)))
    (∣⇒∣ᵤ (M.divisible (≈-trans (≈-sym (M.decode-encode (+ a))) (≈-trans (lift (P.cong M.decode e)) (M.decode-encode (+ 0))))))

  zero-from : ∀ a → N ∣ℕ a → M.encode (+ a) ≡ M.encode (+ 0)
  zero-from a d = M.encode-cong {+ a} {+ 0} (M.mod (∣ᵤ⇒∣ (P.subst (N ∣ℕ_) (P.sym (P.cong ℤ.∣_∣ (ZP.+-identityʳ (+ a)))) d)))

roots-gcd : ∀ d → roots (+ suc d) ≡ gcd (suc d) N
roots-gcd d = P.trans (Σ-ext {N} {g = λ x → indicator (does (N ∣ℕ? (suc d ℕ.* toℕ x)))} (λ x → P.cong indicator (does-⇔
    (λ e → zero-to (suc d ℕ.* toℕ x) (P.trans (P.cong M.encode (ZP.pos-* (suc d) (toℕ x))) e))
    (λ n∣ → P.trans (P.cong M.encode (P.sym (ZP.pos-* (suc d) (toℕ x)))) (zero-from (suc d ℕ.* toℕ x) n∣))
    (root? (+ suc d) x) (N ∣ℕ? (suc d ℕ.* toℕ x)))))
  (P.trans (Σ-count N (λ y → does (N ∣ℕ? (suc d ℕ.* y)))) (roots-count N (suc d)))
