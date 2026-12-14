{-# OPTIONS --safe --without-K #-}
-- The common kernel {C | A·C = 0, C·B = 0} is parametrized by
-- ν(A) × ν(Bᵀ) matrices.
--
-- Let A : m × n and B : p × q, K_A, K_T the kernel generators of A and Bᵀ
-- with coordinates S_A, S_T (`LinearAlgebra.KernelBasis`). The maps
--   encode X = K_A · X · K_Tᵀ        decode C = S_A · C · S_Tᵀ
-- between ν(A) × ν(Bᵀ) matrices and n × p matrices satisfy
--   A·encode X = 0,  encode X·B = 0,  decode (encode X) = X,
--   encode (decode C) = C  whenever A·C = 0 and C·B = 0.
-- Both maps are products with fixed matrices, hence linear. The proofs use
-- only associativity, transposition and the identities of KernelBasis.
-- Reference: the kernel of C ↦ (A·C, C·B) is ker A ⊗ ker Bᵀ; see
--   R. A. Horn and C. R. Johnson, Topics in Matrix Analysis,
--   Cambridge University Press, 1991, Chapter 4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.TensorKernel {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id; dot-row; dot-col; dot-sym)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.KernelBasis isField inverse nontrivial
  using (K; Coord; kernel-generators; coordinates-of-generators; generators-span)
open CommutativeRing Field using (0#; zeroˡ; zeroʳ; *-comm)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

infix 4 _≈_
_≈_ : ∀ {m n} → Matrix m n → Matrix m n → Set
M ≈ N = ∀ i j → M i j ≡ N i j

≈-trans : ∀ {m n} {M N P : Matrix m n} → M ≈ N → N ≈ P → M ≈ P
≈-trans e f i j = trans (e i j) (f i j)

≈-sym : ∀ {m n} {M N : Matrix m n} → M ≈ N → N ≈ M
≈-sym e i j = sym (e i j)

∙-assoc : ∀ {m n p r} (A : Matrix m n) (B : Matrix n p) (C : Matrix p r) → (A ∙ B) ∙ C ≈ A ∙ (B ∙ C)
∙-assoc A B C i l = Product.assoc A B i (λ k → C k l)

∙-congˡ : ∀ {m n p} {A A′ : Matrix m n} (B : Matrix n p) → A ≈ A′ → A ∙ B ≈ A′ ∙ B
∙-congˡ {n = n} B e i j = sum-cong-≋ {n} (λ l → cong (_* _) (e i l))
  where open CommutativeRing Field using (_*_)

∙-congʳ : ∀ {m n p} (A : Matrix m n) {B B′ : Matrix n p} → B ≈ B′ → A ∙ B ≈ A ∙ B′
∙-congʳ {n = n} A e i j = sum-cong-≋ {n} (λ l → cong (_ *_) (e l j))
  where open CommutativeRing Field using (_*_)

zero-left : ∀ {m n p} {A : Matrix m n} (B : Matrix n p) → (∀ i j → A i j ≡ 0#) → ∀ i j → (A ∙ B) i j ≡ 0#
zero-left {n = n} B z i j = trans (sum-cong-≋ {n} (λ l → trans (cong (_* _) (z i l)) (zeroˡ _))) (sum-zero n)
  where open CommutativeRing Field using (_*_)

zero-right : ∀ {m n p} (A : Matrix m n) {B : Matrix n p} → (∀ i j → B i j ≡ 0#) → ∀ i j → (A ∙ B) i j ≡ 0#
zero-right {n = n} A z i j = trans (sum-cong-≋ {n} (λ l → trans (cong (_ *_) (z l j)) (zeroʳ _))) (sum-zero n)
  where open CommutativeRing Field using (_*_)

Id-left : ∀ {k n} (X : Matrix k n) → Id k ∙ X ≈ X
Id-left X i j = dot-row i (λ l → X l j)

Id-right : ∀ {m k} (X : Matrix m k) → X ∙ Id k ≈ X
Id-right X i j = dot-col (X i) j

Id-sym : ∀ k → Id k ᵀ ≈ Id k
Id-sym k i j with i ≟ j | j ≟ i
... | yes _ | yes _ = refl
... | no _ | no _ = refl
... | yes refl | no ne = Data.Empty.⊥-elim (ne refl)
  where import Data.Empty
... | no ne | yes refl = Data.Empty.⊥-elim (ne refl)
  where import Data.Empty

∙-transpose : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) → (A ∙ B) ᵀ ≈ (B ᵀ) ∙ (A ᵀ)
∙-transpose A B i j = dot-sym (A j) (λ l → B l i)

module _ {m n p q′} (A : Matrix m n) (B : Matrix p q′) where
  private
    Ka = K A
    Sa = Coord A
    Kt = K (B ᵀ)
    St = Coord (B ᵀ)
    νA = Solve.nullity A
    νT = Solve.nullity (B ᵀ)

  encode : Matrix νA νT → Matrix n p
  encode X = (Ka ∙ X) ∙ (Kt ᵀ)

  decode : Matrix n p → Matrix νA νT
  decode C = (Sa ∙ C) ∙ (St ᵀ)

  private
    -- K_Tᵀ·B = (Bᵀ·K_T)ᵀ = 0.
    Kt-B : ∀ i j → ((Kt ᵀ) ∙ B) i j ≡ 0#
    Kt-B i j = trans (sym (∙-transpose (B ᵀ) Kt i j)) (kernel-generators (B ᵀ) j i)

    -- K_Tᵀ·S_Tᵀ = (S_T·K_T)ᵀ = I.
    Kt-St : (Kt ᵀ) ∙ (St ᵀ) ≈ Id νT
    Kt-St i j = trans (sym (∙-transpose St Kt i j))
      (trans (coordinates-of-generators (B ᵀ) j i) (Id-sym νT i j))

  encode-left : ∀ (X : Matrix νA νT) i j → (A ∙ encode X) i j ≡ 0#
  encode-left X i j = trans (≈-sym (∙-assoc A (Ka ∙ X) (Kt ᵀ)) i j)
    (zero-left (Kt ᵀ) (λ a b → trans (≈-sym (∙-assoc A Ka X) a b) (zero-left X (kernel-generators A) a b)) i j)

  encode-right : ∀ (X : Matrix νA νT) i j → (encode X ∙ B) i j ≡ 0#
  encode-right X i j = trans (∙-assoc (Ka ∙ X) (Kt ᵀ) B i j) (zero-right (Ka ∙ X) Kt-B i j)

  decode-encode : ∀ (X : Matrix νA νT) → decode (encode X) ≈ X
  decode-encode X =
    ≈-trans (∙-congˡ (St ᵀ) step)
    (≈-trans (∙-assoc X (Kt ᵀ) (St ᵀ))
    (≈-trans (∙-congʳ X Kt-St) (Id-right X)))
    where
    step : Sa ∙ ((Ka ∙ X) ∙ (Kt ᵀ)) ≈ X ∙ (Kt ᵀ)
    step = ≈-trans (≈-sym (∙-assoc Sa (Ka ∙ X) (Kt ᵀ)))
      (∙-congˡ (Kt ᵀ) (≈-trans (≈-sym (∙-assoc Sa Ka X))
        (≈-trans (∙-congˡ X (coordinates-of-generators A)) (Id-left X))))

  -- K_A·(S_A·C) = C when A·C = 0.
  span-left : ∀ (C : Matrix n p) → (∀ i j → (A ∙ C) i j ≡ 0#) → Ka ∙ (Sa ∙ C) ≈ C
  span-left C ac j l = generators-span A (λ k → C k l) (λ i → ac i l) j

  -- C·(S_Tᵀ·K_Tᵀ) = C when C·B = 0.
  span-right : ∀ (C : Matrix n p) → (∀ i j → (C ∙ B) i j ≡ 0#) → C ∙ ((St ᵀ) ∙ (Kt ᵀ)) ≈ C
  span-right C cb i j =
    trans (dot-cong (C i) (λ l → sym (∙-transpose Kt St l j)))
    (trans (dot-sym (C i) (λ l → dot (Kt j) (λ a → St a l)))
    (trans (sym (dot-dot (Kt j) St (C i)))
           (generators-span (B ᵀ) (C i) (λ k → trans (dot-sym (λ l → B l k) (C i)) (cb i k)) j)))

  encode-decode : ∀ (C : Matrix n p) → (∀ i j → (A ∙ C) i j ≡ 0#) → (∀ i j → (C ∙ B) i j ≡ 0#) → encode (decode C) ≈ C
  encode-decode C ac cb =
    ≈-trans (∙-congˡ (Kt ᵀ) (≈-sym (∙-assoc Ka (Sa ∙ C) (St ᵀ))))
    (≈-trans (∙-assoc (Ka ∙ (Sa ∙ C)) (St ᵀ) (Kt ᵀ))
    (≈-trans (∙-congˡ ((St ᵀ) ∙ (Kt ᵀ)) (span-left C ac)) (span-right C cb)))
