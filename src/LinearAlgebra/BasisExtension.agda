{-# OPTIONS --safe --without-K #-}
-- Extending an independent family to a basis of F^d.
--
-- Span membership is decided by solving Σᵢ cᵢvᵢ = x
-- (`LinearAlgebra.AffineSolve.decide`, `in-span?`). If v is independent
-- and e is not in its span, then (e, v) is independent (`extend`): in
-- c₀e + Σ cᵢvᵢ = 0, a nonzero c₀ would put e in the span. Scanning the
-- standard basis vectors and adding each one outside the current span
-- (`complete`) yields an independent family that contains the original
-- vectors (as its last ones) and spans every standard basis vector.
-- Source: ePrint 2026/2880, Section 5.1, Lemmas 1–2 (bases containing
--   given vectors, e.g. 1 in a field extension); standard linear algebra
--   (S. Lang, Linear Algebra, 3rd ed., Chapter I, §5).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃)
module LinearAlgebra.BasisExtension {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; dot; _≐_)
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (decide; Solution)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; *-comm; zeroˡ; +-identityˡ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_; con)

-- Σᵢ cᵢ vᵢ.
combo : ∀ {r d} → Row r → (Fin r → Row d) → Row d
combo c v j = sum (λ i → c i * v i j)

InSpan : ∀ {r d} → (Fin r → Row d) → Row d → Set
InSpan v x = Σ (Row _) λ c → combo c v ≐ x

Independent : ∀ {r d} → (Fin r → Row d) → Set
Independent v = ∀ c → combo c v ≐ (λ _ → 0#) → ∀ i → c i ≡ 0#

in-span? : ∀ {r d} (v : Fin r → Row d) x → InSpan v x ⊎ ¬ InSpan v x
in-span? {r} {d} v x with decide (λ j i → v i j) x
... | inj₁ (c , s) = inj₁ (c , λ j → trans (sum-cong-≋ {r} (λ i → *-comm (c i) (v i j))) (s j))
... | inj₂ none = inj₂ (λ (c , s) → none c (λ j → trans (sum-cong-≋ {r} (λ i → *-comm (v i j) (c i))) (s j)))

private
  head-combo : ∀ {r d} (c : Row (suc r)) e (v : Fin r → Row d) j → combo c (cons e v) j ≡ c Fin.zero * e j + combo (tail c) v j
  head-combo c e v j = refl

extend : ∀ {r d} (v : Fin r → Row d) e → Independent v → ¬ InSpan v e → Independent (cons e v)
extend {r} {d} v e indep outside c zero-combo = go
  where
  rest-zero : c Fin.zero ≡ 0# → ∀ i → tail c i ≡ 0#
  rest-zero c₀ = indep (tail c) (λ j → trans (sym (trans (cong (_+ combo (tail c) v j) (trans (cong (_* e j) c₀) (zeroˡ (e j)))) (+-identityˡ _))) (zero-combo j))
  go : ∀ i → c i ≡ 0#
  go i with c Fin.zero ≟ 0#
  go Fin.zero | yes c₀ = c₀
  go (Fin.suc i) | yes c₀ = rest-zero c₀ i
  go i | no c₀≢0 = ⊥-elim (outside ((λ k → - (y * tail c k)) , λ j → solved j))
    where
    y = proj₁ (inverse (c Fin.zero) c₀≢0)
    inv = proj₂ (inverse (c Fin.zero) c₀≢0)
    -- e = −y·Σ cᵢvᵢ, from c₀e + Σ cᵢvᵢ = 0 and c₀y = 1.
    solved : ∀ j → combo (λ k → - (y * tail c k)) v j ≡ e j
    solved j = trans (sum-cong-≋ {r} (λ k → solve 3 (λ y a b → (:- (y :* a)) :* b := :- y :* (a :* b)) refl y (tail c k) (v k j)))
      (trans (sym (*-distribˡ-sum {r} (- y) (λ k → tail c k * v k j)))
        (trans (cong (- y *_) (cancel (zero-combo j)))
          (trans (solve 3 (λ y c e → :- y :* (:- (c :* e)) := (c :* y) :* e) refl y (c Fin.zero) (e j)) (trans (cong (_* e j) inv) (CommutativeRing.*-identityˡ Field (e j))))))
      where
      cancel : ∀ {a b} → a + b ≡ 0# → b ≡ - a
      cancel {a} {b} h = trans (solve 2 (λ a b → b := (a :+ b) :+ :- a) refl a b) (trans (cong (_+ - a) h) (+-identityˡ (- a)))

------------------------------------------------------------------------
-- The scan

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All

private
  -- The span grows when a vector is added, and contains the new vector.
  span-mono : ∀ {r d} (v : Fin r → Row d) e {x} → InSpan v x → InSpan (cons e v) x
  span-mono v e (c , s) = cons 0# c , λ j → trans (cong (_+ combo c v j) (zeroˡ (e j))) (trans (+-identityˡ _) (s j))

  span-self : ∀ {r d} (v : Fin r → Row d) e → InSpan (cons e v) e
  span-self {r} v e = cons 1# (λ _ → 0#) , λ j → trans (cong₂ _+_ (CommutativeRing.*-identityˡ Field (e j))
    (trans (sum-cong-≋ {r} (λ k → zeroˡ (v k j))) (zeros r))) (CommutativeRing.+-identityʳ Field (e j))
    where
    zeros : ∀ n → sum {n} (λ _ → 0#) ≡ 0#
    zeros zero = refl
    zeros (suc n) = trans (+-identityˡ _) (zeros n)

record State {d r₀ : ℕ} (v₀ : Fin r₀ → Row d) : Set where
  field
    rank : ℕ
    family : Fin rank → Row d
    independent : Independent family
    keeps : ∀ i → Σ (Fin rank) λ j → family j ≡ v₀ i
open State public

-- Scan candidates; afterwards every candidate is in the span.
complete : ∀ {d r₀} {v₀ : Fin r₀ → Row d} (cs : List (Row d)) (st : State v₀) →
  Σ (State v₀) λ st′ → All (InSpan (family st′)) cs × (∀ x → InSpan (family st) x → InSpan (family st′) x)
complete [] st = st , [] , λ x s → s
complete (c ∷ cs) st with in-span? (family st) c
... | inj₁ inside with complete cs st
...   | st′ , all , grow = st′ , grow c inside ∷ all , grow
complete (c ∷ cs) st | inj₂ outside with complete cs st₁
  where
  st₁ = record { rank = suc (rank st) ; family = cons c (family st)
               ; independent = extend (family st) c (independent st) outside
               ; keeps = λ i → Fin.suc (proj₁ (keeps st i)) , proj₂ (keeps st i) }
... | st′ , all , grow = st′ , grow c (span-self (family st) c) ∷ all , λ x s → grow x (span-mono (family st) c s)

------------------------------------------------------------------------
-- A basis containing the given vectors

open import Data.List.Base using (map; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-allFin)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does)
import Data.Fin.Properties as FinP

unit : ∀ {d} → Fin d → Row d
unit k j = if does (k FinP.≟ j) then 1# else 0#

private
  -- Σ_k x_k·unit_k(j) = x_j.
  expand : ∀ {d} (x : Row d) j → sum (λ k → x k * unit k j) ≡ x j
  expand {suc d} x Fin.zero = trans (cong₂ _+_ (CommutativeRing.*-identityʳ Field (x Fin.zero)) (trans (sum-cong-≋ {d} (λ k → CommutativeRing.zeroʳ Field (x (Fin.suc k)))) (zeros d))) (CommutativeRing.+-identityʳ Field _)
    where
    zeros : ∀ n → sum {n} (λ _ → 0#) ≡ 0#
    zeros zero = refl
    zeros (suc n) = trans (+-identityˡ _) (zeros n)
  expand {suc d} x (Fin.suc j) = trans (cong (_+ sum {d} (λ k → x (Fin.suc k) * unit k j)) (CommutativeRing.zeroʳ Field (x Fin.zero))) (trans (+-identityˡ _) (expand (λ k → x (Fin.suc k)) j))

  -- Linear combinations of vectors in the span stay in the span.
  combine : ∀ {r d} (v : Fin r → Row d) (x : Row d) → (∀ k → InSpan v (unit k)) → InSpan v x
  combine {r} {d} v x span = (λ i → sum (λ k → x k * proj₁ (span k) i)) , λ j → begin
    sum (λ i → sum (λ k → x k * proj₁ (span k) i) * v i j)
      ≡⟨ sum-cong-≋ {r} (λ i → trans (CommutativeRing.*-comm Field _ (v i j)) (*-distribˡ-sum {d} (v i j) (λ k → x k * proj₁ (span k) i))) ⟩
    sum (λ i → sum (λ k → v i j * (x k * proj₁ (span k) i)))
      ≡⟨ ∑-comm {r} {d} (λ i k → v i j * (x k * proj₁ (span k) i)) ⟩
    sum (λ k → sum (λ i → v i j * (x k * proj₁ (span k) i)))
      ≡⟨ sum-cong-≋ {d} (λ k → trans (sum-cong-≋ {r} (λ i → solve 3 (λ a b c → a :* (b :* c) := b :* (c :* a)) refl (v i j) (x k) (proj₁ (span k) i))) (sym (*-distribˡ-sum {r} (x k) (λ i → proj₁ (span k) i * v i j)))) ⟩
    sum (λ k → x k * combo (proj₁ (span k)) v j)
      ≡⟨ sum-cong-≋ {d} (λ k → cong (x k *_) (proj₂ (span k) j)) ⟩
    sum (λ k → x k * unit k j)
      ≡⟨ expand x j ⟩
    x j ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (∑-comm)
    import Relation.Binary.PropositionalEquality

-- An independent family v₀ extends to an independent spanning family that
-- contains it.
basis : ∀ {d r₀} (v₀ : Fin r₀ → Row d) → Independent v₀ →
  Σ (State v₀) λ st → ∀ x → InSpan (family st) x
basis {d} v₀ indep with complete (map unit (allFin d)) (record { rank = _ ; family = v₀ ; independent = indep ; keeps = λ i → i , refl })
... | st , all , _ = st , λ x → combine (family st) x (λ k → All.lookup all (∈-map⁺ unit (∈-allFin k)))
