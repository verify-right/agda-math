{-# OPTIONS --safe --without-K #-}
-- Kronecker products of matrices over a commutative semiring.
--
-- Rows and columns of A ⊗ B are indexed by Fin (m * p), identified with
-- Fin m × Fin p through the standard library's `combine`/`remQuot`:
--   (A ⊗ B) (combine i k) (combine j l) = A i j * B k l     (`entry`).
-- Results:
--   * mixed product (A ⊗ B)(C ⊗ D) = AC ⊗ BD               (`mixed-product`),
--   * I ⊗ I = I                                             (`identity`),
--   * (A ⊗ B)ᵀ = Aᵀ ⊗ Bᵀ                                    (`transpose`),
--   * tr (A ⊗ B) = tr A · tr B                              (`trace`),
--   * Kronecker powers: (AB)^⊗k = A^⊗k B^⊗k, (Aᵀ)^⊗k = (A^⊗k)ᵀ
--     (`power-mul`, `power-transpose`).
-- Provenance:
--   Mathlib `Matrix.mul_kronecker_mul`, `Matrix.one_kronecker_one`,
--   `Matrix.kronecker_transpose`, `Matrix.trace_kronecker`
--   (Mathlib/LinearAlgebra/Matrix/Kronecker.lean);
--   TauCeti e84b508324fd0391cea732ce74fb4c3d597edc83,
--   TauCeti/LinearAlgebra/Matrix/Kronecker/Power.lean,
--   `Matrix.kroneckerPower_mul`, `Matrix.transpose_kroneckerPower`.
--   Specialization: indices are Fin types and the power is the iterated
--   binary product A ⊗ (A ⊗ (… ⊗ [1])) instead of an indexed product.
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.Kronecker {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring public

------------------------------------------------------------------------
-- Sums over Fin (m + n) and Fin (m * n)

sum-↑ : ∀ m {n} (f : Fin (m ℕ.+ n) → Carrier) →
  sum f ≈ sum {m} (λ i → f (i ↑ˡ n)) + sum {n} (λ j → f (m ↑ʳ j))
sum-↑ ℕ.zero f = sym (+-identityˡ _)
sum-↑ (ℕ.suc m) f = trans (+-cong refl (sum-↑ m (f ∘ suc))) (sym (+-assoc _ _ _))

sum-combine : ∀ m {n} (f : Fin (m ℕ.* n) → Carrier) →
  sum f ≈ sum {m} (λ i → sum {n} (λ j → f (combine i j)))
sum-combine ℕ.zero f = refl
sum-combine (ℕ.suc m) {n} f = begin
  sum f
    ≈⟨ sum-↑ n f ⟩
  sum {n} (λ j → f (j ↑ˡ (m ℕ.* n))) + sum {m ℕ.* n} (λ x → f (n ↑ʳ x))
    ≈⟨ +-cong refl (sum-combine m (λ x → f (n ↑ʳ x))) ⟩
  sum {ℕ.suc m} (λ i → sum {n} (λ j → f (combine i j)))  ∎

-- (Σ f)(Σ g) = Σ_i Σ_j f i · g j.
sum-product : ∀ {m n} (f : Fin m → Carrier) (g : Fin n → Carrier) →
  sum f * sum g ≈ sum {m} (λ i → sum {n} (λ j → f i * g j))
sum-product {m} {n} f g = trans (*-distribʳ-sum {m} (sum g) f)
  (sum-cong-≋ {m} (λ i → *-distribˡ-sum {n} (f i) g))

------------------------------------------------------------------------
-- The Kronecker product

infixl 8 _⊗_
pair : ∀ {m n p q} → Matrix m n → Matrix p q → Fin m × Fin p → Fin n × Fin q → Carrier
pair A B (i , k) (j , l) = A i j * B k l

_⊗_ : ∀ {m n p q} → Matrix m n → Matrix p q → Matrix (m ℕ.* p) (n ℕ.* q)
(_⊗_ {m} {n} {p} {q} A B) x y = pair A B (remQuot {m} p x) (remQuot {n} q y)

entry : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) i j k l →
  (A ⊗ B) (combine i k) (combine j l) ≡ A i j * B k l
entry {p = p} {q} A B i j k l =
  P.cong₂ (pair A B) (remQuot-combine {k = p} i k) (remQuot-combine {k = q} j l)

-- Every index of Fin (m * p) is a `combine`: reduce an entrywise claim to
-- pairs of indices.
by-pairs : ∀ {m n p q} {M N : Matrix (m ℕ.* p) (n ℕ.* q)} →
  (∀ i j k l → M (combine i k) (combine j l) ≈ N (combine i k) (combine j l)) → M ≋ N
by-pairs {m} {n} {p} {q} {M} {N} h x y =
  P.subst₂ (λ x y → M x y ≈ N x y) (combine-remQuot {m} p x) (combine-remQuot {n} q y)
    (h (proj₁ (remQuot {m} p x)) (proj₁ (remQuot {n} q y)) (proj₂ (remQuot {m} p x)) (proj₂ (remQuot {n} q y)))

mixed-product : ∀ {m n o p q r} (A : Matrix m n) (B : Matrix p q) (C : Matrix n o) (D : Matrix q r) →
  (A ⊗ B) · (C ⊗ D) ≋ (A · C) ⊗ (B · D)
mixed-product {m} {n} {o} {p} {q} {r} A B C D = by-pairs {m} {o} {p} {r} λ i j k l → begin
  sum (λ z → (A ⊗ B) (combine i k) z * (C ⊗ D) z (combine j l))
    ≈⟨ sum-combine n _ ⟩
  sum {n} (λ s → sum {q} (λ t → (A ⊗ B) (combine i k) (combine s t) * (C ⊗ D) (combine s t) (combine j l)))
    ≈⟨ sum-cong-≋ {n} (λ s → sum-cong-≋ {q} (λ t →
         reflexive (P.cong₂ _*_ (entry A B i s k t) (entry C D s j t l)))) ⟩
  sum {n} (λ s → sum {q} (λ t → (A i s * B k t) * (C s j * D t l)))
    ≈⟨ sum-cong-≋ {n} (λ s → sum-cong-≋ {q} (λ t → swap-middle _ _ _ _)) ⟩
  sum {n} (λ s → sum {q} (λ t → (A i s * C s j) * (B k t * D t l)))
    ≈⟨ sum-product {n} {q} (λ s → A i s * C s j) (λ t → B k t * D t l) ⟨
  (A · C) i j * (B · D) k l
    ≡⟨ entry (A · C) (B · D) i j k l ⟨
  ((A · C) ⊗ (B · D)) (combine i k) (combine j l)  ∎
  where
  swap-middle : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
  swap-middle a b c d = begin
    (a * b) * (c * d)  ≈⟨ *-assoc a b _ ⟩
    a * (b * (c * d))  ≈⟨ *-cong refl (*-assoc b c d) ⟨
    a * ((b * c) * d)  ≈⟨ *-cong refl (*-cong (*-comm b c) refl) ⟩
    a * ((c * b) * d)  ≈⟨ *-cong refl (*-assoc c b d) ⟩
    a * (c * (b * d))  ≈⟨ *-assoc a c _ ⟨
    (a * c) * (b * d)  ∎

------------------------------------------------------------------------
-- Identity

-- I on Fin (m + n) splits into blocks.
private
  I-ˡˡ : ∀ {m} n (a b : Fin m) → I (a ↑ˡ n) (b ↑ˡ n) ≡ I a b
  I-ˡˡ n zero zero = P.refl
  I-ˡˡ n zero (suc b) = P.refl
  I-ˡˡ n (suc a) zero = P.refl
  I-ˡˡ n (suc a) (suc b) = I-ˡˡ n a b

  I-ʳʳ : ∀ m {n} (a b : Fin n) → I (m ↑ʳ a) (m ↑ʳ b) ≡ I a b
  I-ʳʳ ℕ.zero a b = P.refl
  I-ʳʳ (ℕ.suc m) a b = I-ʳʳ m a b

  I-ˡʳ : ∀ {m n} (a : Fin m) (b : Fin n) → I (a ↑ˡ n) (m ↑ʳ b) ≡ 0#
  I-ˡʳ zero b = P.refl
  I-ˡʳ (suc a) b = I-ˡʳ a b

  I-ʳˡ : ∀ {m n} (a : Fin n) (b : Fin m) → I (m ↑ʳ a) (b ↑ˡ n) ≡ 0#
  I-ʳˡ a zero = P.refl
  I-ʳˡ a (suc b) = I-ʳˡ a b

I-combine : ∀ {m p} (i j : Fin m) (k l : Fin p) → I (combine i k) (combine j l) ≈ I i j * I k l
I-combine {ℕ.suc m} {p} zero zero k l = trans (reflexive (I-ˡˡ (m ℕ.* p) k l)) (sym (*-identityˡ _))
I-combine {ℕ.suc m} {p} zero (suc j) k l = trans (reflexive (I-ˡʳ k (combine j l))) (sym (zeroˡ _))
I-combine {ℕ.suc m} {p} (suc i) zero k l = trans (reflexive (I-ʳˡ (combine i k) l)) (sym (zeroˡ _))
I-combine {ℕ.suc m} {p} (suc i) (suc j) k l = trans (reflexive (I-ʳʳ p (combine i k) (combine j l))) (I-combine i j k l)

identity : ∀ {m p} → I {m} ⊗ I {p} ≋ I
identity {m} {p} = by-pairs {m} {m} {p} {p} λ i j k l → trans (reflexive (entry I I i j k l)) (sym (I-combine i j k l))

------------------------------------------------------------------------
-- Transpose and trace

transpose : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) → (A ⊗ B) ᵀ ≋ A ᵀ ⊗ B ᵀ
transpose A B x y = refl

tr : ∀ {n} → Matrix n n → Carrier
tr M = sum (λ i → M i i)

trace : ∀ {m p} (A : Matrix m m) (B : Matrix p p) → tr (A ⊗ B) ≈ tr A * tr B
trace {m} {p} A B = begin
  tr (A ⊗ B)                                                    ≈⟨ sum-combine m _ ⟩
  sum {m} (λ i → sum {p} (λ k → (A ⊗ B) (combine i k) (combine i k)))
    ≈⟨ sum-cong-≋ {m} (λ i → sum-cong-≋ {p} (λ k → reflexive (entry A B i i k k))) ⟩
  sum {m} (λ i → sum {p} (λ k → A i i * B k k))                 ≈⟨ sum-product (λ i → A i i) (λ k → B k k) ⟨
  tr A * tr B                                                   ∎

------------------------------------------------------------------------
-- Congruence and Kronecker powers

⊗-cong : ∀ {m n p q} {A A′ : Matrix m n} {B B′ : Matrix p q} → A ≋ A′ → B ≋ B′ → A ⊗ B ≋ A′ ⊗ B′
⊗-cong {p = p} {q} e f x y = *-cong (e _ _) (f _ _)

-- A^⊗0 is the 1 × 1 matrix [1]; A^⊗(k+1) = A ⊗ A^⊗k.
power : ∀ {m n} k → Matrix m n → Matrix (m ^ k) (n ^ k)
power ℕ.zero A x y = 1#
power (ℕ.suc k) A = A ⊗ power k A

power-cong : ∀ {m n} k {A A′ : Matrix m n} → A ≋ A′ → power k A ≋ power k A′
power-cong ℕ.zero e x y = refl
power-cong (ℕ.suc k) e = ⊗-cong e (power-cong k e)

power-mul : ∀ {m n o} k (A : Matrix m n) (B : Matrix n o) → power k (A · B) ≋ power k A · power k B
power-mul ℕ.zero A B zero zero = sym (trans (+-identityʳ _) (*-identityˡ _))
power-mul {m} {n} {o} (ℕ.suc k) A B = ≋-trans (⊗-cong {m} {o} {m ^ k} {o ^ k} {A · B} {A · B} ≋-refl (power-mul k A B))
                                  (≋-sym (mixed-product A (power k A) B (power k B)))

power-transpose : ∀ {m n} k (A : Matrix m n) → power k (A ᵀ) ≋ (power k A) ᵀ
power-transpose ℕ.zero A x y = refl
power-transpose {m} {n} (ℕ.suc k) A = ≋-trans (⊗-cong {n} {m} {n ^ k} {m ^ k} {A ᵀ} {A ᵀ} ≋-refl (power-transpose k A)) (≋-sym (transpose A (power k A)))
