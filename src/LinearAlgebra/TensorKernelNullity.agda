{-# OPTIONS --safe --without-K #-}
-- Nullity of the stacked map C ↦ (A·C, C·B).
--
-- Vectorize C : n × p by columns (`Matrix.KroneckerVec.vec`, a vector over
-- Fin (p * n)). By Roth's column lemma
--   vec (A·C·Iᵀ) = (I_p ⊗ A)·vec C,     vec (I·C·(Bᵀ)ᵀ) = (Bᵀ ⊗ I_n)·vec C,
-- so the stacked matrix H = [I_p ⊗ A ; Bᵀ ⊗ I_n] has kernel {vec C | A·C = 0,
-- C·B = 0}. With K_A, K_T, S_A, S_T from `KernelBasis`, E = K_T ⊗ K_A and
-- D = S_T ⊗ S_A are the flattened `TensorKernel.encode` and `decode`:
--   H·E = (I·K_T ⊗ A·K_A ; Bᵀ·K_T ⊗ I·K_A) = 0,
--   D·E = S_T·K_T ⊗ S_A·K_A = I,
--   E·D·vec C = vec (encode (decode C)) = vec C on the kernel.
-- `KernelDimension.kernel-nullity` then gives
--   nullity H = ν(Bᵀ)·ν(A).
-- Reference: W. E. Roth, Bull. AMS 40 (1934) 461–468, for the column lemma.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.TensorKernelNullity {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_)
open import Data.Fin.Base as Fin using (splitAt; _↑ˡ_; _↑ʳ_; combine; remQuot)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; dot; dot-cong; module Solve; Kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id)
open import LinearAlgebra.KernelBasis isField inverse nontrivial
  using (K; Coord; kernel-generators; coordinates-of-generators)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (kernel-nullity)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import Data.Nat.Properties using (≤-antisym)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
import Matrix.KroneckerVec (CommutativeRing.commutativeSemiring Field) as KV
open CommutativeRing Field using (0#; 1#; zeroˡ; zeroʳ) renaming (_*_ to _⋆_)

-- Vertical concatenation.
stack : ∀ {a b c} → Matrix a c → Matrix b c → Matrix (a + b) c
stack {a} {b} U V i = [ U , V ] (splitAt a i)

stack-zero : ∀ {a b c d} (U : Matrix a c) (V : Matrix b c) (E : Matrix c d) →
  (∀ i k → (U ∙ E) i k ≡ 0#) → (∀ i k → (V ∙ E) i k ≡ 0#) → ∀ i k → (stack U V ∙ E) i k ≡ 0#
stack-zero {a} U V E u v i k = go (splitAt a i)
  where
  go : ∀ s → dot ([ U , V ] s) (λ j → E j k) ≡ 0#
  go (inj₁ j) = u j k
  go (inj₂ j) = v j k

stack-top : ∀ {a b c} (U : Matrix a c) (V : Matrix b c) x → Kernel (stack U V) x → Kernel U x
stack-top {a} {b} U V x ker i =
  trans (cong (λ s → dot ([ U , V ] s) x) (sym (splitAt-↑ˡ a i b))) (ker (i ↑ˡ b))

stack-bottom : ∀ {a b c} (U : Matrix a c) (V : Matrix b c) x → Kernel (stack U V) x → Kernel V x
stack-bottom {a} {b} U V x ker i =
  trans (cong (λ s → dot ([ U , V ] s) x) (sym (splitAt-↑ʳ a b i))) (ker (a ↑ʳ i))

stack-kernel : ∀ {a b c} (U : Matrix a c) (V : Matrix b c) x → Kernel U x → Kernel V x → Kernel (stack U V) x
stack-kernel {a} U V x ku kv i = go (splitAt a i)
  where
  go : ∀ s → dot ([ U , V ] s) x ≡ 0#
  go (inj₁ j) = ku j
  go (inj₂ j) = kv j

-- The order of the blocks does not change the nullity.
nullity-swap : ∀ {a b c} (U : Matrix a c) (V : Matrix b c) →
  Solve.nullity (stack U V) ≡ Solve.nullity (stack V U)
nullity-swap U V = ≤-antisym
  (nullity-mono (stack U V) (stack V U) (λ x k → stack-kernel V U x (stack-bottom U V x k) (stack-top U V x k)))
  (nullity-mono (stack V U) (stack U V) (λ x k → stack-kernel U V x (stack-bottom V U x k) (stack-top V U x k)))

------------------------------------------------------------------------
-- Kronecker facts

private
  Id≋I : ∀ k → KR._≋_ (Id k) (KR.I {k})
  Id≋I (suc k) Fin.zero Fin.zero = refl
  Id≋I (suc k) Fin.zero (Fin.suc j) = refl
  Id≋I (suc k) (Fin.suc i) Fin.zero = refl
  Id≋I (suc k) (Fin.suc i) (Fin.suc j) = Id≋I k i j

  zero-⊗ʳ : ∀ {a b c d} (X : Matrix a b) (Z : Matrix c d) → (∀ k l → Z k l ≡ 0#) →
    ∀ x y → (X KR.⊗ Z) x y ≡ 0#
  zero-⊗ʳ X Z z = KR.by-pairs {M = X KR.⊗ Z} {N = λ _ _ → 0#}
    (λ i j k l → trans (KR.entry X Z i j k l) (trans (cong (_ ⋆_) (z k l)) (zeroʳ _)))

  zero-⊗ˡ : ∀ {a b c d} (X : Matrix a b) (Z : Matrix c d) → (∀ i j → X i j ≡ 0#) →
    ∀ x y → (X KR.⊗ Z) x y ≡ 0#
  zero-⊗ˡ X Z z = KR.by-pairs {M = X KR.⊗ Z} {N = λ _ _ → 0#}
    (λ i j k l → trans (KR.entry X Z i j k l) (trans (cong (_⋆ _) (z i j)) (zeroˡ _)))

-- The Kronecker identity is a unit for the product.
I-∙ : ∀ {a b} (X : Matrix a b) → (KR.I {a} ∙ X) ≈ X
I-∙ X = ≈-trans (∙-congˡ X (λ i j → sym (Id≋I _ i j))) (Id-left X)

I-sym : ∀ k → (KR.I {k} KR.ᵀ) ≈ KR.I {k}
I-sym k i j = trans (sym (Id≋I k j i)) (trans (Id-sym k i j) (Id≋I k i j))

∙-Iᵀ : ∀ {a b} (X : Matrix a b) → (X ∙ (KR.I {b} KR.ᵀ)) ≈ X
∙-Iᵀ {b = b} X = ≈-trans (∙-congʳ X (λ i j → trans (sym (Id≋I b j i)) (Id-sym b i j))) (Id-right X)

module _ {m n p q′} (A : Matrix m n) (B : Matrix p q′) where
  private
    νA = Solve.nullity A
    νT = Solve.nullity (B ᵀ)
    H₁ : Matrix (p * m) (p * n)
    H₁ = KR.I {p} KR.⊗ A
    H₂ : Matrix (q′ * n) (p * n)
    H₂ = (B ᵀ) KR.⊗ KR.I {n}
    E : Matrix (p * n) (νT * νA)
    E = K (B ᵀ) KR.⊗ K A
    D : Matrix (νT * νA) (p * n)
    D = Coord (B ᵀ) KR.⊗ Coord A

  -- The stacked map C ↦ (A·C, C·B) on vectorized matrices.
  stacked : Matrix (p * m + q′ * n) (p * n)
  stacked = stack H₁ H₂

  private
    HE : ∀ i k → (stacked ∙ E) i k ≡ 0#
    HE = stack-zero H₁ H₂ E
      (λ i k → trans (KR.mixed-product (KR.I {p}) A (K (B ᵀ)) (K A) i k)
                 (zero-⊗ʳ (KR.I {p} ∙ K (B ᵀ)) (A ∙ K A) (kernel-generators A) i k))
      (λ i k → trans (KR.mixed-product (B ᵀ) (KR.I {n}) (K (B ᵀ)) (K A) i k)
                 (zero-⊗ˡ ((B ᵀ) ∙ K (B ᵀ)) (KR.I {n} ∙ K A) (kernel-generators (B ᵀ)) i k))

    sk : KR._≋_ (Coord (B ᵀ) ∙ K (B ᵀ)) (KR.I {νT})
    sk a b = trans (coordinates-of-generators (B ᵀ) a b) (Id≋I νT a b)

    ak : KR._≋_ (Coord A ∙ K A) (KR.I {νA})
    ak a b = trans (coordinates-of-generators A a b) (Id≋I νA a b)

    DE : ∀ i k → (D ∙ E) i k ≡ Id (νT * νA) i k
    DE i k = trans (KR.mixed-product (Coord (B ᵀ)) (Coord A) (K (B ᵀ)) (K A) i k)
      (trans (KR.⊗-cong sk ak i k)
      (trans (KR.identity {νT} {νA} i k) (sym (Id≋I (νT * νA) i k))))

    -- vec respects entrywise equality.
    vec-cong : ∀ {a b} {X Y : Matrix a b} → X ≈ Y → KV.vec X KV.≐ KV.vec Y
    vec-cong {a} {b} e y = e (proj₂ (remQuot {b} a y)) (proj₁ (remQuot {b} a y))

    I-Id : ∀ k → (KR.I {k} KR.ᵀ) ≈ Id k
    I-Id k i j = trans (sym (Id≋I k j i)) (Id-sym k i j)

    module _ (x : KV.Vector (p * n)) (ker : Kernel stacked x) where
      C : Matrix n p
      C = KV.unvec {n} {p} x

      xv : KV.vec C KV.≐ x
      xv = KV.vec-unvec {n} {p} x

      -- Pairing a Kronecker row with x is the pairing with vec C.
      swap : ∀ {r} (M : Matrix r (p * n)) y → dot (M y) x ≡ KV.mulVec M (KV.vec C) y
      swap M y = dot-cong (M y) (λ z → sym (xv z))

      AC : ∀ i k → (A ∙ C) i k ≡ 0#
      AC i k = trans (sym (trans (∙-congʳ (A ∙ C) (I-Id p) i k) (Id-right (A ∙ C) i k)))
        (trans (sym (KV.vec-entry (A KR.· C KR.· (KR.I {p} KR.ᵀ)) i k))
        (trans (sym (KV.kronecker-mulVec-vec A C (KR.I {p}) (combine k i)))
        (trans (sym (swap H₁ (combine k i))) (stack-top H₁ H₂ x ker (combine k i)))))

      CB : ∀ i k → (C ∙ B) i k ≡ 0#
      CB i k = trans (sym (∙-congˡ B (≈-trans (∙-congˡ C (λ a b → sym (Id≋I n a b))) (Id-left C)) i k))
        (trans (sym (KV.vec-entry (KR.I {n} KR.· C KR.· ((B ᵀ) KR.ᵀ)) i k))
        (trans (sym (KV.kronecker-mulVec-vec (KR.I {n}) C (B ᵀ) (combine k i)))
        (trans (sym (swap H₂ (combine k i))) (stack-bottom H₁ H₂ x ker (combine k i)))))

      decoded : ∀ i → dot (D i) x ≡ KV.vec (decode A B C) i
      decoded i = trans (swap D i) (KV.kronecker-mulVec-vec (Coord A) C (Coord (B ᵀ)) i) 

    span : ∀ x → Kernel stacked x → ∀ j → dot (E j) (λ i → dot (D i) x) ≡ x j
    span x ker j = trans (dot-cong (E j) (decoded x ker))
      (trans (KV.kronecker-mulVec-vec (K A) (decode A B (C x ker)) (K (B ᵀ)) j)
      (trans (vec-cong (encode-decode A B (C x ker) (AC x ker) (CB x ker)) j) (xv x ker j)))

  nullity-stacked : Solve.nullity stacked ≡ νT * νA
  nullity-stacked = kernel-nullity stacked E D HE DE span
