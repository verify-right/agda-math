{-# OPTIONS --safe --without-K #-}
-- Rank and minors over a finite field.
--
-- Let A be m × n with rank k and split factorization A = C·E, E = D·A,
-- E·P = I_k (`RankTranspose.Split`). Then also D·C = I_k (`DC≡I`):
--   D·C = D·C·(E·P) = (D·(C·E))·P = (D·A)·P = E·P = I.
-- A minor A[T, S] (rows T, columns S, words of length r) equals the
-- product C[T, −]·E[−, S] with inner dimension k, so by Cauchy–Binet
-- (`Matrix.CauchyBinet.cauchy-binet`) it is a sum over increasing words of
-- length r in Fin k. If r > k there are none (`increasing-length`), so
-- every r × r minor vanishes (`minor-vanishes`).
-- For r = k, Cauchy–Binet applied to E·P = I_k and D·C = I_k gives
-- det I = 1 as a sum, so some summand is nonzero (`nonzero-summand`):
-- this yields increasing column indices S with det E[−, S] ≠ 0 and row
-- indices T with det C[T, −] ≠ 0. By multiplicativity
-- (`Matrix.Determinant.det-mul`) det A[T, S] = det C[T, −]·det E[−, S] ≠ 0
-- (`nonzero-minor`, explicit witnesses T, S).
-- Together: rank A is the largest r with a nonzero r × r minor. The
-- statement "every r < rank A has a nonzero r × r minor" is not proved
-- here.
-- Constructive finite-field counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/Rank.lean,
--   `le_rank_iff_minor` (the cases r > rank and r = rank).
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea,
--   1959, Chapter I, §3 (rank as the order of a nonvanishing minor).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankMinors {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_; toℕ<n)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as P
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; module Split)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; 0#; 1#; *-assoc; *-comm; zeroˡ; zeroʳ; *-identityʳ; +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
import Matrix.Base (CommutativeRing.semiring Field) as MB
import Matrix.Determinant
open import Matrix.Determinant Field using (det; box; det-mul; det-identity; det-cong; rows-times)
open import Matrix.Determinant.Sign Field using (Increasing; increasing?)
open import Matrix.CauchyBinet Field using (cauchy-binet; restrict; increasing-weight)

------------------------------------------------------------------------
-- Field and counting facts

private
  nonzero-* : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  nonzero-* {a} {b} a≢0 b≢0 ab≡0 with inverse b b≢0
  ... | b′ , bb′ = a≢0 (begin
    a                ≡⟨ sym (*-identityʳ a) ⟩
    a * 1#           ≡⟨ cong (a *_) (sym bb′) ⟩
    a * (b * b′)     ≡⟨ sym (*-assoc a b b′) ⟩
    (a * b) * b′     ≡⟨ cong (_* b′) ab≡0 ⟩
    0# * b′          ≡⟨ zeroˡ b′ ⟩
    0#               ∎)
    where open P.≡-Reasoning

  factorˡ : ∀ {a b} → a * b ≢ 0# → a ≢ 0#
  factorˡ {a} {b} ne a≡0 = ne (trans (cong (_* b) a≡0) (zeroˡ b))

  factorʳ : ∀ {a b} → a * b ≢ 0# → b ≢ 0#
  factorʳ {a} {b} ne b≡0 = ne (trans (cong (a *_) b≡0) (zeroʳ a))

-- A nonempty increasing word of length d in Fin m starting at ≥ ℓ has ℓ + d ≤ m.
increasing-length : ∀ {m d} ℓ (a : Fin m) (v : Vec (Fin m) d) → Increasing ℓ (a ∷ v) → ℓ ℕ.+ suc d ≤ m
increasing-length {m} ℓ a [] (ℓ≤a , _) = subst (_≤ m) (ℕP.+-comm 1 ℓ) (ℕP.≤-trans (s≤s ℓ≤a) (toℕ<n a))
increasing-length {m} ℓ a (b ∷ v) (ℓ≤a , inc) = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc ℓ _))
  (ℕP.≤-trans (s≤s (ℕP.+-monoˡ-≤ _ ℓ≤a)) (increasing-length (suc (F.toℕ a)) b v inc))

private
  -- A sum with a nonzero value has a nonzero term.
  nonzero-sum : ∀ {n} (g : Fin n → Fin q) → sum g ≢ 0# → Σ (Fin n) λ a → g a ≢ 0#
  nonzero-sum {zero} g ne = ⊥-elim (ne refl)
  nonzero-sum {suc n} g ne with g F.zero ≟ 0#
  ... | no g0 = F.zero , g0
  ... | yes g0 with nonzero-sum (λ a → g (F.suc a)) (λ z → ne (trans (cong₂ _+_ g0 z) (+-identityʳ 0#)))
  ...   | a , ga = F.suc a , ga

  nonzero-box : ∀ {m d} (G : Vec (Fin m) d → Fin q) → box G ≢ 0# → Σ (Vec (Fin m) d) λ v → G v ≢ 0#
  nonzero-box {d = zero} G ne = [] , ne
  nonzero-box {d = suc d} G ne with nonzero-sum (λ a → box (λ v → G (a ∷ v))) ne
  ... | a , na with nonzero-box (λ v → G (a ∷ v)) na
  ...   | v , nv = a ∷ v , nv

  box-zero : ∀ {m d} (G : Vec (Fin m) d → Fin q) → (∀ v → G v ≡ 0#) → box G ≡ 0#
  box-zero {d = zero} G z = z []
  box-zero {m} {suc d} G z = trans (sum-cong-≋ {m} (λ a → box-zero (λ v → G (a ∷ v)) (λ v → z (a ∷ v)))) (zeros m)
    where open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using () renaming (sum-replicate-zero to zeros)

  Id≋I : ∀ k i j → Id k i j ≡ MB.I {k} i j
  Id≋I (suc k) F.zero F.zero = refl
  Id≋I (suc k) F.zero (F.suc j) = refl
  Id≋I (suc k) (F.suc i) F.zero = refl
  Id≋I (suc k) (F.suc i) (F.suc j) = Id≋I k i j

  -- D of a product of tabulated rows is the determinant of the product.
  rows-tabulate : ∀ {d k m} (f : Fin d → Fin k → Fin q) (B : Fin k → Fin m → Fin q) →
    rows-times (tabulate f) B ≡ tabulate (λ a j → sum (λ l → f a l * B l j))
  rows-tabulate f B = sym (tabulate-∘ (λ r j → sum (λ l → r l * B l j)) f)

  map-lookup : ∀ {d m} {X : Set} (f : Fin m → X) (v : Vec (Fin m) d) → map f v ≡ tabulate (λ a → f (lookup v a))
  map-lookup f [] = refl
  map-lookup f (x ∷ v) = cong (f x ∷_) (map-lookup f v)

  map-restrict : ∀ {d k n} (S : Vec (Fin n) d) (f : Fin k → Fin n → Fin q) →
    map (restrict S) (tabulate f) ≡ tabulate (λ i b → f i (lookup S b))
  map-restrict S f = sym (tabulate-∘ (restrict S) f)

-- The minor of A with rows T and columns S.
minor : ∀ {m n r} → Matrix m n → Vec (Fin m) r → Vec (Fin n) r → Fin q
minor A T S = det (λ a b → A (lookup T a) (lookup S b))

module Minors {m n} (A : Matrix m n) where
  open Split A public using (k; C; E; D; P; A≡CE; E≡DA; EP≡I; I≡DAP; rank-pivots)
  private
    module S = Split A
    _≋_ = MB._≋_

  -- D·C = I_k.
  DC≡I : ∀ i l → (D ∙ C) i l ≡ Id k i l
  DC≡I i l = MB.≋-trans step₁ (MB.≋-trans step₂ (MB.≋-trans step₃ (MB.≋-trans step₄ step₅))) i l
    where
    step₁ : (D ∙ C) ≋ ((D ∙ C) ∙ (E ∙ P))
    step₁ = MB.≋-trans (MB.≋-sym (MB.·-identityʳ (D ∙ C))) (MB.·-cong (MB.≋-refl {A = D ∙ C}) (λ i l → trans (sym (Id≋I k i l)) (sym (EP≡I i l))))
    step₂ : ((D ∙ C) ∙ (E ∙ P)) ≋ (((D ∙ C) ∙ E) ∙ P)
    step₂ = MB.≋-sym (MB.·-assoc (D ∙ C) E P)
    step₃ : (((D ∙ C) ∙ E) ∙ P) ≋ ((D ∙ (C ∙ E)) ∙ P)
    step₃ = MB.·-cong (MB.·-assoc D C E) (MB.≋-refl {A = P})
    step₄ : ((D ∙ (C ∙ E)) ∙ P) ≋ ((D ∙ A) ∙ P)
    step₄ = MB.·-cong (MB.·-cong (MB.≋-refl {A = D}) (λ i j → sym (A≡CE i j))) (MB.≋-refl {A = P})
    step₅ : ((D ∙ A) ∙ P) ≋ Id k
    step₅ i l = sym (I≡DAP i l)

  -- Minors as products C[T, −]·E[−, S].
  minor-product : ∀ {r} (T : Vec (Fin m) r) (S′ : Vec (Fin n) r) →
    minor A T S′ ≡ Matrix.Determinant.D Field (rows-times (tabulate (λ a → C (lookup T a))) (λ i b → E i (lookup S′ b)))
  minor-product T S′ = trans (det-cong (λ a b → A≡CE (lookup T a) (lookup S′ b)))
    (cong (Matrix.Determinant.D Field) (sym (rows-tabulate (λ a → C (lookup T a)) (λ i b → E i (lookup S′ b)))))

  -- Minors of size r > k vanish: no increasing word of length r in Fin k.
  minor-vanishes : ∀ {r} (T : Vec (Fin m) (suc r)) (S′ : Vec (Fin n) (suc r)) → k < suc r → minor A T S′ ≡ 0#
  minor-vanishes {r} T S′ big = trans (minor-product T S′)
    (trans (cauchy-binet (tabulate (λ a → C (lookup T a))) (λ i b → E i (lookup S′ b)))
      (box-zero G (λ W → trans (cong (_* rest W) (weight W)) (zeroˡ (rest W)))))
    where
    rs = tabulate (λ a → C (lookup T a))
    B : Fin k → Fin (suc r) → Fin q
    B = λ i b → E i (lookup S′ b)
    rest : Vec (Fin k) (suc r) → Fin q
    rest W = Matrix.Determinant.D Field (map B W) * Matrix.Determinant.D Field (map (restrict W) rs)
    G : Vec (Fin k) (suc r) → Fin q
    G W = increasing-weight W * rest W
    weight : ∀ (W : Vec (Fin k) (suc r)) → increasing-weight W ≡ 0#
    weight (a ∷ v) with increasing? 0 (a ∷ v)
    ... | yes inc = ⊥-elim (ℕP.<⇒≱ big (increasing-length 0 a v inc))
    ... | no _ = refl

  private
    DD = Matrix.Determinant.D Field

    one : ∀ {B : Matrix k k} → (∀ i l → B i l ≡ Id k i l) → det B ≢ 0#
    one {B} e z = nontrivial (trans (sym (det-identity k)) (trans (sym (det-cong (λ i l → trans (e i l) (Id≋I k i l)))) z))

    -- Cauchy–Binet summands of det(E·P) and det(D·C).
    GE : Vec (Fin n) k → Fin q
    GE W = increasing-weight W * (DD (map P W) * DD (map (restrict W) (tabulate E)))
    GC : Vec (Fin m) k → Fin q
    GC W = increasing-weight W * (DD (map C W) * DD (map (restrict W) (tabulate D)))

    GE≢0 : box GE ≢ 0#
    GE≢0 z = one EP≡I (trans (sym (cong DD (rows-tabulate E P))) (trans (cauchy-binet (tabulate E) P) z))
    GC≢0 : box GC ≢ 0#
    GC≢0 z = one DC≡I (trans (sym (cong DD (rows-tabulate D C))) (trans (cauchy-binet (tabulate D) C) z))

    colsW : Vec (Fin n) k
    colsW = proj₁ (nonzero-box GE GE≢0)
    rowsV : Vec (Fin m) k
    rowsV = proj₁ (nonzero-box GC GC≢0)

  -- Columns S with det E[−, S] ≠ 0.
  columns : Σ (Vec (Fin n) k) λ W → det (λ i b → E i (lookup W b)) ≢ 0#
  columns = W , λ z → factorʳ (factorʳ (proj₂ (nonzero-box GE GE≢0))) (trans (cong DD (map-restrict W E)) z)
    where W = colsW

  -- Rows T with det C[T, −] ≠ 0.
  rows : Σ (Vec (Fin m) k) λ V → det (λ a i → C (lookup V a) i) ≢ 0#
  rows = V , λ z → factorˡ (factorʳ (proj₂ (nonzero-box GC GC≢0))) (trans (cong DD (map-lookup C V)) z)
    where V = rowsV

  -- A nonzero k × k minor with explicit rows T and columns S.
  nonzero-minor : Σ (Vec (Fin m) k) λ T → Σ (Vec (Fin n) k) λ S′ → minor A T S′ ≢ 0#
  nonzero-minor = V , W , λ z → nonzero-* (proj₂ rows) (proj₂ columns)
    (trans (sym (det-mul (λ a i → C (lookup V a) i) (λ i b → E i (lookup W b))))
      (trans (sym (det-cong (λ a b → A≡CE (lookup V a) (lookup W b)))) z))
    where
    V = proj₁ rows
    W = proj₁ columns

  -- A nonzero r × r minor forces r ≤ rank A.
  nonzero⇒≤rank : ∀ {r} (T : Vec (Fin m) r) (S′ : Vec (Fin n) r) → minor A T S′ ≢ 0# → r ≤ Solve.rank A
  nonzero⇒≤rank {zero} T S′ _ = z≤n
  nonzero⇒≤rank {suc r} T S′ nz with suc r ℕP.≤? k
  ... | yes le = subst (suc r ≤_) (sym rank-pivots) le
  ... | no gt = ⊥-elim (nz (minor-vanishes T S′ (ℕP.≰⇒> gt)))

  -- The largest nonzero minor has size rank A.
  rank-minor : Σ (Vec (Fin m) (Solve.rank A)) λ T → Σ (Vec (Fin n) (Solve.rank A)) λ S′ → minor A T S′ ≢ 0#
  rank-minor = subst (λ r → Σ (Vec (Fin m) r) λ T → Σ (Vec (Fin n) r) λ S′ → minor A T S′ ≢ 0#) (sym rank-pivots) nonzero-minor
