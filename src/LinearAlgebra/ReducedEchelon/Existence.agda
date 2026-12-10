{-# OPTIONS --safe --without-K #-}
-- Every finite family of rows over a discrete field has a reduced echelon
-- matrix with the same row space (`reduce`).
--
-- Induction on the number of columns. Reduce the tails (columns 1, …) to
-- E₀ by the induction hypothesis. Each row rowᵢ(E₀) is a combination of the
-- tails with coefficients cᵢ; the same combination of the full rows is a
-- lift Lᵢ = (hᵢ, rowᵢ(E₀)). Each original row r has tail Σᵢ d_{r,i}·rowᵢ(E₀),
-- so r − Σᵢ d_{r,i}·Lᵢ = (e_r, 0, …, 0).
--   * If every e_r = 0, then column 0 is free with entries h: E = free h E₀.
--   * If e_r ≠ 0 for some r, then P = e_r⁻¹(r − Σᵢ d_{r,i} Lᵢ) = (1, 0, …, 0)
--     is a new pivot row, the rows Lᵢ − hᵢP = (0, rowᵢ(E₀)) complete it, and
--     E = pivot E₀. Every original row is rowhead·P + Σᵢ d_{r,i}·(0, rowᵢ(E₀)).
-- With `LinearAlgebra.ReducedEchelon.unique`, the matrix is determined by
-- the row space, so row spaces of families over F_q correspond exactly to
-- reduced echelon matrices, counted by `LinearAlgebra.ReducedEchelon.Count`.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter II, §5; K. Hoffman and R. Kunze, Linear Algebra, 2nd ed.,
--   Prentice-Hall, 1971, §1.4, Theorem 5 (every matrix is row-equivalent to
--   a row-reduced echelon matrix).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.ReducedEchelon.Existence {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open import LinearAlgebra.ReducedEchelon isField nontrivial
open CommutativeRing Ring using (_+_; _*_; -_; _-_; 0#; 1#)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (*-distribˡ-sum)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬?)
open ≡-Reasoning


private
  variable n d : ℕ

-- The combination Σ_r c_r·rs_r of a family of rows.
span : (Fin d → Fin n → A) → (Fin d → A) → Fin n → A
span {d = d} rs c j = sum {d} (λ r → c r * rs r j)

-- x lies in the row space of the family rs.
InSpan : (Fin d → Fin n → A) → (Fin n → A) → Set
InSpan {d = d} rs x = Σ (Fin d → A) (λ c → ∀ j → x j ≡ span rs c j)

------------------------------------------------------------------------
-- Linear algebra of coefficient vectors

δ : Fin d → Fin d → A
δ fzero fzero = 𝟙
δ fzero (fsuc _) = 𝟘
δ (fsuc _) fzero = 𝟘
δ (fsuc s) (fsuc r) = δ s r

open CommutativeRing Ring using (+-identityʳ; +-identityˡ; *-identityʳ; *-identityˡ; zeroʳ; zeroˡ; -‿inverseʳ; *-comm)

private
  zeros : ∀ m (f : Fin m → A) → (∀ i → f i ≡ 𝟘) → sum {m} f ≡ 𝟘
  zeros zero f z = refl
  zeros (suc m) f z = trans (cong₂ _+_ (z fzero) (zeros m (λ i → f (fsuc i)) (λ i → z (fsuc i)))) (+-identityʳ 𝟘)

-- Σ_r δ_{s,r}·f_r = f_s.
pick : ∀ {d} (s : Fin d) (f : Fin d → A) → sum {d} (λ r → δ s r * f r) ≡ f s
pick {suc d} fzero f = trans (cong₂ _+_ (*-identityˡ _) (zeros d _ (λ r → zeroˡ _))) (+-identityʳ _)
pick {suc d} (fsuc s) f = trans (cong (_+ sum {d} (λ r → δ s r * f (fsuc r))) (zeroˡ (f fzero))) (trans (+-identityˡ _) (pick s (λ r → f (fsuc r))))

module _ (rs : Fin d → Fin n → A) where

  span-δ : ∀ s j → span rs (δ s) j ≡ rs s j
  span-δ s j = pick s (λ r → rs r j)

  -- span is linear in the coefficients.
  span-lin : ∀ a α b β j → span rs (λ r → a * α r + b * β r) j ≡ a * span rs α j + b * span rs β j
  span-lin a α b β j = begin
    sum {d} (λ r → (a * α r + b * β r) * rs r j)
      ≡⟨ sum-cong-≋ {d} (λ r → solve 5 (λ a x b y v → (a :* x :+ b :* y) :* v := a :* (x :* v) :+ b :* (y :* v)) refl a (α r) b (β r) (rs r j)) ⟩
    sum {d} (λ r → a * (α r * rs r j) + b * (β r * rs r j))
      ≡⟨ ∑-distrib-+ {d} _ _ ⟩
    sum {d} (λ r → a * (α r * rs r j)) + sum {d} (λ r → b * (β r * rs r j))
      ≡⟨ cong₂ _+_ (sym (*-distribˡ-sum {d} a _)) (sym (*-distribˡ-sum {d} b _)) ⟩
    a * span rs α j + b * span rs β j ∎

  -- Combinations of combinations.
  span-sum : ∀ {k} (x : Fin k → A) (c : Fin k → Fin d → A) j →
    span rs (λ r → sum {k} (λ i → x i * c i r)) j ≡ sum {k} (λ i → x i * span rs (c i) j)
  span-sum {k} x c j = begin
    sum {d} (λ r → sum {k} (λ i → x i * c i r) * rs r j)
      ≡⟨ sum-cong-≋ {d} (λ r → trans (*-distribʳ-sum′ (rs r j) (λ i → x i * c i r)) (sum-cong-≋ {k} (λ i → solve 3 (λ x c v → x :* c :* v := x :* (c :* v)) refl (x i) (c i r) (rs r j)))) ⟩
    sum {d} (λ r → sum {k} (λ i → x i * (c i r * rs r j)))
      ≡⟨ ∑-comm {d} {k} (λ r i → x i * (c i r * rs r j)) ⟩
    sum {k} (λ i → sum {d} (λ r → x i * (c i r * rs r j)))
      ≡⟨ sum-cong-≋ {k} (λ i → sym (*-distribˡ-sum {d} (x i) _)) ⟩
    sum {k} (λ i → x i * span rs (c i) j) ∎
    where
    *-distribʳ-sum′ : ∀ {m} v (f : Fin m → A) → sum {m} f * v ≡ sum {m} (λ i → f i * v)
    *-distribʳ-sum′ v f = trans (*-comm _ v) (trans (*-distribˡ-sum v f) (sum-cong-≋ (λ i → *-comm v (f i))))

------------------------------------------------------------------------
-- Reduction

private
  tails : (Fin d → Fin (suc n) → A) → Fin d → Fin n → A
  tails rs r j = rs r (fsuc j)

  minus-zero : ∀ {a b} → a - b ≡ 𝟘 → a ≡ b
  minus-zero {a} {b} e = trans (solve 2 (λ a b → a := (a :- b) :+ b) refl a b) (trans (cong (_+ b) e) (+-identityˡ b))

Reduced : ∀ {n d} → (Fin d → Fin n → A) → Set
Reduced {n} rs = Σ ℕ (λ k → Σ (RREF n k) (λ E → (∀ r → Spans E (rs r)) × (∀ i → InSpan rs (row E i))))

-- One column: from a reduced form of the tails to a reduced form of rs.
extend : (rs : Fin d → Fin (suc n) → A) → Reduced (tails rs) → Reduced rs
extend {d} {n} rs (k₀ , E₀ , down , up) = finish (any? (λ r → ¬? (e r ≟ 𝟘)))
  where
  dc : Fin d → Fin k₀ → A
  dc r = proj₁ (down r)
  c : Fin k₀ → Fin d → A
  c i = proj₁ (up i)
  h : Fin k₀ → A
  h i = span rs (c i) fzero
  -- The head left over after removing the tail of row r.
  e : Fin d → A
  e r = rs r fzero - sum {k₀} (λ i → dc r i * h i)
  finish : Dec (∃ λ r → e r ≢ 𝟘) → Reduced rs
  finish (no none) = k₀ , free (tabulate h) E₀ , down′ , up′
    where
    vanish : ∀ r → e r ≡ 𝟘
    vanish r with e r ≟ 𝟘
    ... | yes z = z
    ... | no nz = ⊥-elim (none (r , nz))
    down′ : ∀ r → Spans (free (tabulate h) E₀) (rs r)
    down′ r = dc r , λ where
      fzero → trans (minus-zero (vanish r)) (sum-cong-≋ {k₀} (λ i → cong (dc r i *_) (sym (lookup∘tabulate h i))))
      (fsuc j) → proj₂ (down r) j
    up′ : ∀ i → InSpan rs (row (free (tabulate h) E₀) i)
    up′ i = c i , λ where
      fzero → lookup∘tabulate h i
      (fsuc j) → proj₂ (up i) j
  finish (yes (s , nz)) = suc k₀ , pivot E₀ , down′ , up′
    where
    u : A
    u = proj₁ (inverse (e s) nz)
    -- Coefficients of the new pivot row P = u·(rs_s − Σᵢ d_{s,i} Lᵢ).
    P : Fin d → A
    P r = u * δ s r + (- u) * sum {k₀} (λ i → dc s i * c i r)
    P-value : ∀ j → span rs P j ≡ u * rs s j + (- u) * sum {k₀} (λ i → dc s i * span rs (c i) j)
    P-value j = trans (span-lin rs u (δ s) (- u) _ j) (cong₂ _+_ (cong (u *_) (span-δ rs s j)) (cong ((- u) *_) (span-sum rs (dc s) c j)))
    P-head : span rs P fzero ≡ 𝟙
    P-head = trans (P-value fzero) (trans (solve 3 (λ u a b → u :* a :+ (:- u) :* b := (a :- b) :* u) refl u (rs s fzero) _)
      (proj₂ (inverse (e s) nz)))
    P-tail : ∀ j → span rs P (fsuc j) ≡ 𝟘
    P-tail j = trans (P-value (fsuc j)) (trans (cong (λ x → u * rs s (fsuc j) + (- u) * x) tail-sum)
      (solve 2 (λ u x → u :* x :+ (:- u) :* x := (con (+ 0))) refl u (rs s (fsuc j))))
      where
      tail-sum : sum {k₀} (λ i → dc s i * span rs (c i) (fsuc j)) ≡ rs s (fsuc j)
      tail-sum = trans (sum-cong-≋ {k₀} (λ i → cong (dc s i *_) (sym (proj₂ (up i) j)))) (sym (proj₂ (down s) j))
    down′ : ∀ r → Spans (pivot E₀) (rs r)
    down′ r = (λ where fzero → rs r fzero ; (fsuc i) → dc r i) , λ where
      fzero → sym (trans (cong₂ _+_ (*-identityʳ _) (zeros k₀ _ (λ i → zeroʳ _))) (+-identityʳ _))
      (fsuc j) → trans (proj₂ (down r) j) (sym (trans (cong (_+ combination E₀ (dc r) j) (zeroʳ (rs r fzero))) (+-identityˡ _)))
    up′ : ∀ i → InSpan rs (row (pivot E₀) i)
    up′ fzero = P , λ where
      fzero → sym P-head
      (fsuc j) → sym (P-tail j)
    up′ (fsuc i) = (λ r → 𝟙 * c i r + (- h i) * P r) , λ j → sym (trans (span-lin rs 𝟙 (c i) (- h i) P j) (value j))
      where
      value : ∀ j → 𝟙 * span rs (c i) j + (- h i) * span rs P j ≡ row (pivot E₀) (fsuc i) j
      value fzero = trans (cong (λ x → 𝟙 * h i + (- h i) * x) P-head) (solve 1 (λ h → (con (+ 1)) :* h :+ (:- h) :* (con (+ 1)) := (con (+ 0))) refl (h i))
      value (fsuc j) = trans (cong (λ x → 𝟙 * span rs (c i) (fsuc j) + (- h i) * x) (P-tail j))
        (trans (solve 2 (λ x h → (con (+ 1)) :* x :+ (:- h) :* (con (+ 0)) := x) refl (span rs (c i) (fsuc j)) (h i)) (sym (proj₂ (up i) j)))

reduce : ∀ {n d} (rs : Fin d → Fin n → A) → Reduced rs
reduce {zero} rs = zero , [] , (λ r → (λ ()) , (λ ())) , (λ ())
reduce {suc n} rs = extend rs (reduce (tails rs))

------------------------------------------------------------------------
-- Row spaces have canonical forms

-- A combination of combinations is a combination.
compose : ∀ {d e} {rs : Fin d → Fin n → A} {ts : Fin e → Fin n → A} {x : Fin n → A} →
  InSpan rs x → (∀ r → InSpan ts (rs r)) → InSpan ts x
compose {d = d} {rs = rs} {ts} {x} (a , ex) h = (λ t → sum {d} (λ r → a r * proj₁ (h r) t)) , λ j → begin
  x j                                                ≡⟨ ex j ⟩
  sum {d} (λ r → a r * rs r j)                       ≡⟨ sum-cong-≋ {d} (λ r → cong (a r *_) (proj₂ (h r) j)) ⟩
  sum {d} (λ r → a r * span ts (proj₁ (h r)) j)      ≡⟨ span-sum ts a (λ r → proj₁ (h r)) j ⟨
  span ts (λ t → sum {d} (λ r → a r * proj₁ (h r) t)) j ∎

-- The rank and the reduced echelon matrix of a family.
form : ∀ {d} (rs : Fin d → Fin n → A) → Σ ℕ (RREF n)
form rs = proj₁ (reduce rs) , proj₁ (proj₂ (reduce rs))

-- Families with the same row space reduce to the same matrix. With
-- `unique`, the reduced echelon form classifies row spaces.
canonical : ∀ {d e} (rs : Fin d → Fin n → A) (ts : Fin e → Fin n → A) →
  (∀ r → InSpan ts (rs r)) → (∀ t → InSpan rs (ts t)) →
  form rs ≡ form ts
canonical rs ts rs⊆ts ts⊆rs =
  unique E E′ (λ i → compose (compose (up i) rs⊆ts) down′) (λ i → compose (compose (up′ i) ts⊆rs) down)
  where
  E = proj₁ (proj₂ (reduce rs))
  E′ = proj₁ (proj₂ (reduce ts))
  down = proj₁ (proj₂ (proj₂ (reduce rs)))
  up = proj₂ (proj₂ (proj₂ (reduce rs)))
  down′ = proj₁ (proj₂ (proj₂ (reduce ts)))
  up′ = proj₂ (proj₂ (proj₂ (reduce ts)))
