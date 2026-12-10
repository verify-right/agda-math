{-# OPTIONS --safe --without-K #-}
-- Gaussian elimination over a discrete field and the kernel parametrization.
--
-- F is a commutative ring with propositional equality, decidable equality
-- and explicit inverses of nonzero elements. A matrix H (m × n) has kernel
-- {x : Hx = 0} (`Kernel`). `eliminate H` returns an echelon shape
-- (`Echelon`): each column is free or a pivot, and a pivot column is
-- determined by the later coordinates, x₀ = r·(x₁, …, x_{n−1}). The kernel
-- is exactly the set of vectors that fit the shape (`forward`,
-- `backward`). `encode` builds the unique fitting vector from values of
-- the free coordinates and `project` reads them back (`recover`,
-- `complete`), so the kernel is in bijection with F^(free-count), and
-- pivots + free columns = n (`count-columns`).
-- Elimination step: a row with H_p0 = a ≠ 0 gives x₀ = −a⁻¹·Σ_{j≥1} H_pj x_j;
-- substituting into every row i gives the residual rows
-- H_i,j+1 + H_i0·r_j on the remaining coordinates (`Step`).
-- Generalizes agda-qec 50aa807, src/LinearAlgebra/Binary/Elimination.agda
--   and Kernel.agda (`eliminate`, `Echelon`, `Fits`, `encode`, `project`,
--   `recover`, `complete`, `count-columns`) from 𝔽₂ to discrete fields.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter II, §5 (row operations and Gauss elimination).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.Elimination {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (any?)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import Relation.Nullary using (yes; no; ¬?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

Field : CommutativeRing _ _
Field = record { isCommutativeRing = isField }
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; +-comm; *-comm; zeroˡ; zeroʳ; +-identityˡ; *-identityˡ; distribˡ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)
import Relation.Binary.PropositionalEquality

Row : ℕ → Set
Row n = Fin n → A

Matrix : ℕ → ℕ → Set
Matrix m n = Fin m → Row n

_≐_ : ∀ {n} → Row n → Row n → Set
x ≐ y = ∀ i → x i ≡ y i

dot : ∀ {n} → Row n → Row n → A
dot r x = sum (λ i → r i * x i)

Kernel : ∀ {m n} → Matrix m n → Row n → Set
Kernel H x = ∀ i → dot (H i) x ≡ 0#

------------------------------------------------------------------------
-- Dot products

dot-cong : ∀ {n} (r : Row n) {x y} → x ≐ y → dot r x ≡ dot r y
dot-cong {n} r e = sum-cong-≋ {n} (λ i → cong (r i *_) (e i))

dot-add : ∀ {n} (r s x : Row n) → dot (λ i → r i + s i) x ≡ dot r x + dot s x
dot-add {n} r s x = trans (sum-cong-≋ {n} (λ i → trans (*-comm _ _) (trans (distribˡ (x i) (r i) (s i)) (cong₂ _+_ (*-comm _ _) (*-comm _ _))))) (∑-distrib-+ {n} _ _)

dot-scale : ∀ {n} c (r x : Row n) → dot (λ i → c * r i) x ≡ c * dot r x
dot-scale {n} c r x = trans (sum-cong-≋ {n} (λ i → solve 3 (λ c a b → (c :* a) :* b := c :* (a :* b)) refl c (r i) (x i))) (sym (*-distribˡ-sum {n} c _))

------------------------------------------------------------------------
-- Echelon shapes

data Echelon : ℕ → Set where
  end : Echelon 0
  free : ∀ {n} → Echelon n → Echelon (suc n)
  pivot : ∀ {n} → Row n → Echelon n → Echelon (suc n)

Fits : ∀ {n} → Echelon n → Row n → Set
Fits end x = ⊤
Fits (free e) x = Fits e (tail x)
Fits (pivot r e) x = (x Fin.zero ≡ dot r (tail x)) × Fits e (tail x)

record Reduction {m n} (H : Matrix m n) : Set where
  constructor reduced
  field
    shape : Echelon n
    forward : ∀ x → Kernel H x → Fits shape x
    backward : ∀ x → Fits shape x → Kernel H x
open Reduction public

module Step {m n} (H : Matrix m (suc n)) (p : Fin m) (nonzero : H p Fin.zero ≢ 0#) where
  private
    a = H p Fin.zero
    b = Σ.proj₁ (inverse a nonzero)
    ab = Σ.proj₂ (inverse a nonzero)
    open import Data.Product.Base as Σ using ()

  -- x₀ = r·(x₁, …), r_j = −a⁻¹·H_p,j+1.
  r : Row n
  r j = (- b) * H p (Fin.suc j)

  residual : Matrix m n
  residual i j = H i (Fin.suc j) + H i Fin.zero * r j

  solve-pivot : ∀ x → Kernel H x → x Fin.zero ≡ dot r (tail x)
  solve-pivot x ker = sym (trans (dot-scale (- b) (λ j → H p (Fin.suc j)) (tail x)) (begin
    (- b) * t                              ≡⟨ solve 4 (λ a b x t → (:- b) :* t := (:- b) :* (a :* x :+ t) :+ (a :* b) :* x) refl a b (x Fin.zero) t ⟩
    (- b) * (a * x Fin.zero + t) + (a * b) * x Fin.zero ≡⟨ cong₂ (λ u v → (- b) * u + v * x Fin.zero) (ker p) ab ⟩
    (- b) * 0# + 1# * x Fin.zero           ≡⟨ trans (cong₂ _+_ (zeroʳ (- b)) (*-identityˡ _)) (+-identityˡ _) ⟩
    x Fin.zero                             ∎))
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    t = dot (λ j → H p (Fin.suc j)) (tail x)

  substitute : ∀ x → x Fin.zero ≡ dot r (tail x) → ∀ i → dot (residual i) (tail x) ≡ dot (H i) x
  substitute x eq i = trans (dot-add (λ j → H i (Fin.suc j)) (λ j → H i Fin.zero * r j) (tail x))
    (trans (cong (dot (λ j → H i (Fin.suc j)) (tail x) +_) (trans (dot-scale (H i Fin.zero) r (tail x)) (cong (H i Fin.zero *_) (sym eq))))
           (+-comm _ _))

eliminate : ∀ {m n} (H : Matrix m n) → Reduction H
eliminate {n = zero} H = reduced end (λ _ _ → tt) (λ x _ i → refl)
eliminate {n = suc n} H with any? (λ i → ¬? (H i Fin.zero ≟ 0#))
... | no none = reduced (free (shape rec))
    (λ x k → forward rec (tail x) (λ i → trans (same x i) (k i)))
    (λ x fit i → trans (sym (same x i)) (backward rec (tail x) fit i))
  where
  rec = eliminate (λ i → tail (H i))
  same : ∀ x i → dot (tail (H i)) (tail x) ≡ dot (H i) x
  same x i with H i Fin.zero ≟ 0#
  ... | no ne = ⊥-elim (none (i , ne))
  ... | yes z = sym (trans (cong (λ c → c * x Fin.zero + dot (tail (H i)) (tail x)) z) (trans (cong (_+ dot (tail (H i)) (tail x)) (zeroˡ _)) (+-identityˡ _)))
... | yes (p , nonzero) = reduced (pivot (Step.r H p nonzero) (shape rec)) to from
  where
  open Step H p nonzero
  rec = eliminate residual
  to : ∀ x → Kernel H x → Fits (pivot r (shape rec)) x
  to x k = solve-pivot x k , forward rec (tail x) (λ i → trans (substitute x (solve-pivot x k) i) (k i))
  from : ∀ x → Fits (pivot r (shape rec)) x → Kernel H x
  from x (eq , fit) i = trans (sym (substitute x eq i)) (backward rec (tail x) fit i)

------------------------------------------------------------------------
-- The kernel as F^(free-count)

free-count pivots : ∀ {n} → Echelon n → ℕ
free-count end = 0
free-count (free e) = suc (free-count e)
free-count (pivot r e) = free-count e
pivots end = 0
pivots (free e) = pivots e
pivots (pivot r e) = suc (pivots e)

count-columns : ∀ {n} (e : Echelon n) → pivots e ℕ.+ free-count e ≡ n
count-columns end = refl
count-columns (free e) = trans (Data.Nat.Properties.+-suc _ _) (cong suc (count-columns e))
  where import Data.Nat.Properties
count-columns (pivot r e) = cong suc (count-columns e)

encode : ∀ {n} (e : Echelon n) → Row (free-count e) → Row n
encode end u ()
encode (free e) u = cons (u Fin.zero) (encode e (tail u))
encode (pivot r e) u = cons (dot r x) x where x = encode e u

project : ∀ {n} (e : Echelon n) → Row n → Row (free-count e)
project end x ()
project (free e) x = cons (x Fin.zero) (project e (tail x))
project (pivot r e) x = project e (tail x)

project-cong : ∀ {k} (ε : Echelon k) {x y : Row k} → x ≐ y → project ε x ≐ project ε y
project-cong end eq ()
project-cong (free ε) eq Fin.zero = eq Fin.zero
project-cong (free ε) eq (Fin.suc i) = project-cong ε (λ j → eq (Fin.suc j)) i
project-cong (pivot r ε) eq i = project-cong ε (λ j → eq (Fin.suc j)) i

valid : ∀ {n} (e : Echelon n) u → Fits e (encode e u)
valid end u = tt
valid (free e) u = valid e (tail u)
valid (pivot r e) u = refl , valid e u

recover : ∀ {n} (e : Echelon n) u → project e (encode e u) ≐ u
recover end u ()
recover (free e) u Fin.zero = refl
recover (free e) u (Fin.suc i) = recover e (tail u) i
recover (pivot r e) u i = recover e u i

complete : ∀ {n} (e : Echelon n) x → Fits e x → encode e (project e x) ≐ x
complete end x fit ()
complete (free e) x fit Fin.zero = refl
complete (free e) x fit (Fin.suc i) = complete e (tail x) fit i
complete (pivot r e) x (eq , fit) Fin.zero = trans (dot-cong r (complete e (tail x) fit)) (sym eq)
complete (pivot r e) x (eq , fit) (Fin.suc i) = complete e (tail x) fit i

module Solve {m n} (H : Matrix m n) where
  reduction = eliminate H
  e = shape reduction
  nullity = free-count e
  rank = pivots e
  generate = encode e
  coordinates = project e
  rank-nullity : rank ℕ.+ nullity ≡ n
  rank-nullity = count-columns e
  sound : ∀ u → Kernel H (generate u)
  sound u = backward reduction _ (valid e u)
  reconstruct : ∀ x → Kernel H x → generate (coordinates x) ≐ x
  reconstruct x k = complete e x (forward reduction x k)
  unique : ∀ u → coordinates (generate u) ≐ u
  unique = recover e
