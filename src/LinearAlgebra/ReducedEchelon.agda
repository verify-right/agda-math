{-# OPTIONS --safe --without-K #-}
-- Reduced echelon matrices and the uniqueness of the reduced echelon form.
--
-- `RREF n k` is the type of k × n matrices in reduced echelon form, built
-- by prepending columns:
--   * `pivot E`: a new column that starts a new row. That row is
--     (1, 0, …, 0), and the new column is the unit vector of that row.
--   * `free v E`: a new column with arbitrary entries v ∈ Aᵏ.
-- In such a matrix the last nonzero entry of each row is a 1 (its pivot),
-- and the pivot columns are unit vectors. This is the usual reduced row
-- echelon form with the column order reversed. Building columns on the
-- right-hand side of the matrix gives the Gaussian binomial recursion
-- [n+1, k+1] = [n, k] + q^(k+1)·[n, k+1] of `Combinatorics.QBinomial`.
--
-- Uniqueness (`unique`): if every row of E lies in the row space of E′ and
-- vice versa, then E and E′ have the same rank and are equal. The proof is
-- by induction on columns, using two facts:
--   * a combination Σ cᵢ·rowᵢ takes the value cᵢ at the pivot column of
--     row i (`at-pivot`), so rows are independent and coefficients can be
--     read off;
--   * dropping the first column maps the row space of E onto that of its
--     tail (`tail-span`).
-- A row (1, 0, …, 0) cannot lie in the span of rows whose first entry is
-- free, because its tail forces all coefficients to vanish, so a pivot
-- column and a free column cannot correspond. This needs 1 ≠ 0.
-- Assumptions: a commutative ring with propositional equality and 1 ≠ 0;
-- no inverses and no decidable equality.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter II, §5 (row echelon form); K. Hoffman and R. Kunze, Linear
--   Algebra, 2nd ed., Prentice-Hall, 1971, §2.5, Theorem 9 (row-equivalent
--   row-reduced echelon matrices are equal).
-- Related: Mathlib has no reduced echelon form at
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b; `LinearAlgebra.Elimination`
--   in this repository computes column echelon shapes of kernels.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ReducedEchelon {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)

Ring : CommutativeRing _ _
Ring = record { isCommutativeRing = isRing }
open CommutativeRing Ring using (_+_; _*_; 0#; 1#; +-identityˡ; +-identityʳ; *-identityʳ; *-identityˡ; zeroʳ; zeroˡ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋)
open ≡-Reasoning

private
  variable n k : ℕ

data RREF : ℕ → ℕ → Set where
  []    : RREF zero zero
  pivot : RREF n k → RREF (suc n) (suc k)
  free  : Vec A k → RREF n k → RREF (suc n) k

-- Entry (i, j).
row : RREF n k → Fin k → Fin n → A
row (pivot E) fzero fzero = 𝟙
row (pivot E) fzero (fsuc j) = 𝟘
row (pivot E) (fsuc i) fzero = 𝟘
row (pivot E) (fsuc i) (fsuc j) = row E i j
row (free v E) i fzero = lookup v i
row (free v E) i (fsuc j) = row E i j

-- The pivot column of row i.
pivot-column : RREF n k → Fin k → Fin n
pivot-column (pivot E) fzero = fzero
pivot-column (pivot E) (fsuc i) = fsuc (pivot-column E i)
pivot-column (free v E) i = fsuc (pivot-column E i)

-- The combination Σᵢ cᵢ·rowᵢ.
combination : RREF n k → (Fin k → A) → Fin n → A
combination {k = k} E c j = sum {k} (λ i → c i * row E i j)

-- x lies in the row space of E.
Spans : RREF n k → (Fin n → A) → Set
Spans {k = k} E x = Σ (Fin k → A) (λ c → ∀ j → x j ≡ combination E c j)

-- Every row of E lies in the row space of E′.
_⊑_ : ∀ {k k′} → RREF n k → RREF n k′ → Set
E ⊑ E′ = ∀ i → Spans E′ (row E i)

------------------------------------------------------------------------
-- Sums

private
  sum-zeros : ∀ m (f : Fin m → A) → (∀ i → f i ≡ 𝟘) → sum {m} f ≡ 𝟘
  sum-zeros zero f z = refl
  sum-zeros (suc m) f z = trans (cong₂ _+_ (z fzero) (sum-zeros m (λ i → f (fsuc i)) (λ i → z (fsuc i)))) (+-identityʳ 𝟘)

  -- c₀·0 + Σ cᵢ₊₁·xᵢ = Σ cᵢ₊₁·xᵢ.
  drop-zero : ∀ (a s : A) → a * 𝟘 + s ≡ s
  drop-zero a s = trans (cong (_+ s) (zeroʳ a)) (+-identityˡ s)

  vec-ext : ∀ {m} (u v : Vec A m) → (∀ i → lookup u i ≡ lookup v i) → u ≡ v
  vec-ext [] [] _ = refl
  vec-ext (x ∷ u) (y ∷ v) e = cong₂ _∷_ (e fzero) (vec-ext u v (λ i → e (fsuc i)))

------------------------------------------------------------------------
-- Coefficients at pivots

-- Σᵢ cᵢ·rowᵢ(p_l) = c_l.
at-pivot : (E : RREF n k) (c : Fin k → A) (l : Fin k) → combination E c (pivot-column E l) ≡ c l
at-pivot {k = suc k} (pivot E) c fzero = begin
  c fzero * 𝟙 + sum {k} (λ i → c (fsuc i) * 𝟘)
    ≡⟨ cong₂ _+_ (*-identityʳ _) (sum-zeros k _ (λ i → zeroʳ _)) ⟩
  c fzero + 𝟘
    ≡⟨ +-identityʳ _ ⟩
  c fzero ∎
at-pivot (pivot E) c (fsuc l) = trans (drop-zero (c fzero) _) (at-pivot E (λ i → c (fsuc i)) l)
at-pivot (free v E) c l = at-pivot E c l

-- Σ_l rowᵢ(p_l)·w_l = wᵢ: row i is the unit vector at its own pivot.
unit : (E : RREF n k) (i : Fin k) (w : Fin k → A) → sum {k} (λ l → row E i (pivot-column E l) * w l) ≡ w i
unit {k = suc k} (pivot E) fzero w = begin
  𝟙 * w fzero + sum {k} (λ l → 𝟘 * w (fsuc l))
    ≡⟨ cong₂ _+_ (*-identityˡ _) (sum-zeros k _ (λ l → zeroˡ _)) ⟩
  w fzero + 𝟘
    ≡⟨ +-identityʳ _ ⟩
  w fzero ∎
unit {k = suc k} (pivot E) (fsuc i) w = trans (cong (_+ sum {k} (λ l → row E i (pivot-column E l) * w (fsuc l))) (zeroˡ (w fzero))) (trans (+-identityˡ _) (unit E i (λ l → w (fsuc l))))
unit (free v E) i w = unit E i w

------------------------------------------------------------------------
-- Dropping the first column

-- Spanning passes to tails: dropping column 0 of a combination of
-- `pivot E` or `free v E` gives a combination of E.
tail-pivot : ∀ {E : RREF n k} {x : Fin (suc n) → A} → Spans (pivot E) x → Spans E (λ j → x (fsuc j))
tail-pivot (c , e) = (λ i → c (fsuc i)) , λ j → trans (e (fsuc j)) (drop-zero (c fzero) _)

tail-free : ∀ {v : Vec A k} {E : RREF n k} {x : Fin (suc n) → A} → Spans (free v E) x → Spans E (λ j → x (fsuc j))
tail-free (c , e) = c , λ j → e (fsuc j)

private
  -- Containment of row spaces passes to tails.
  pp : ∀ {k′} {E : RREF n k} {E′ : RREF n k′} → pivot E ⊑ pivot E′ → E ⊑ E′
  pp h i = tail-pivot (h (fsuc i))

  ff : ∀ {k′} {v : Vec A k} {v′ : Vec A k′} {E : RREF n k} {E′ : RREF n k′} → free v E ⊑ free v′ E′ → E ⊑ E′
  ff h i = tail-free (h i)

  -- If x spans in E and vanishes after column 0, all coefficients are 0.
  coefficients-vanish : (E : RREF n k) (c : Fin k → A) → (∀ j → 𝟘 ≡ combination E c j) → ∀ l → c l ≡ 𝟘
  coefficients-vanish E c z l = sym (trans (z (pivot-column E l)) (at-pivot E c l))

  -- A row (1, 0, …, 0) is not in the span of `free v E`.
  no-unit : ∀ {v : Vec A k} {E : RREF n k} {x : Fin (suc n) → A} →
    x fzero ≡ 𝟙 → (∀ j → x (fsuc j) ≡ 𝟘) → Spans (free v E) x → ⊥
  no-unit {k = k} {v = v} {E = E} {x} one rest (c , e) = nontrivial (begin
    𝟙                                  ≡⟨ sym one ⟩
    x fzero                            ≡⟨ e fzero ⟩
    sum {k} (λ l → c l * lookup v l)   ≡⟨ sum-cong-≋ {k} (λ l → trans (cong (_* lookup v l) (zero-coefficients l)) (zeroˡ _)) ⟩
    sum {k} (λ l → 𝟘)                  ≡⟨ sum-zeros k (λ _ → 𝟘) (λ _ → refl) ⟩
    𝟘 ∎)
    where
    zero-coefficients = coefficients-vanish E c (λ j → trans (sym (rest j)) (e (fsuc j)))

  -- The first column of free v E is determined by the row space.
  first-column : ∀ {v v′ : Vec A k} {E : RREF n k} → free v E ⊑ free v′ E → v ≡ v′
  first-column {k = k} {v = v} {v′} {E} h = vec-ext v v′ λ i → let (c , e) = h i in begin
    lookup v i                                             ≡⟨ e fzero ⟩
    sum {k} (λ l → c l * lookup v′ l)                      ≡⟨ sum-cong-≋ {k} (λ l → cong (_* lookup v′ l) (read e l)) ⟩
    sum {k} (λ l → row E i (pivot-column E l) * lookup v′ l) ≡⟨ unit E i (lookup v′) ⟩
    lookup v′ i ∎
    where
    -- cₗ is the entry of row i at the pivot of row l.
    read : ∀ {i c} → (∀ j → row (free v E) i j ≡ combination (free v′ E) c j) → ∀ l → c l ≡ row E i (pivot-column E l)
    read {c = c} e l = sym (trans (e (fsuc (pivot-column E l))) (at-pivot E c l))

------------------------------------------------------------------------
-- Uniqueness

unique : ∀ {k k′} (E : RREF n k) (E′ : RREF n k′) → E ⊑ E′ → E′ ⊑ E → (k , E) ≡ (k′ , E′)
unique [] [] _ _ = refl
unique (pivot E) (pivot E′) h h′ with unique E E′ (pp h) (pp h′)
... | refl = refl
unique (free v E) (free v′ E′) h h′ with unique E E′ (ff h) (ff h′)
... | refl with first-column h
... | refl = refl
unique (pivot E) (free v′ E′) h h′ = ⊥-elim (no-unit refl (λ j → refl) (h fzero))
unique (free v E) (pivot E′) h h′ = ⊥-elim (no-unit refl (λ j → refl) (h′ fzero))
