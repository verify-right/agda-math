{-# OPTIONS --safe --without-K #-}
-- Min-plus (tropical) matrix products over ℕ.
--
-- For n × n matrices with entries in ℕ (n ≥ 1, written Fin (suc n)),
--   (A ⊗ B)(i, j) = min_k A(i, k) + B(k, j)                       (`_⊗_`).
-- The product is associative (`⊗-assoc`): + distributes over min on both
-- sides (`min-+ˡ`, `min-+ʳ`), and minima over two indices commute
-- (`min-swap`). Read as path weights, (A ⊗ B)(i, j) is the least weight
-- of a two-step walk i → k → j, and iterated products give shortest walks
-- of fixed length (`power-walks`), the basis of min-plus APSP algorithms.
--
-- With ∞ as zero, min and + form an idempotent semiring (`minPlus`). The laws
-- of min, of the product and of walks are those of matrices over a semiring,
-- read through `min-sum`. A finite distance is a category enriched in it.
-- Reference: R. Williams, "Faster all-pairs shortest paths via circuit
-- complexity", SIAM J. Comput. 47 (2018) (min-plus products and APSP);
-- Lean counterpart: anthropics/formal-math, 3sum-apsp,
-- `agreement_minPlusProduct`.
module Algebra.MinPlus where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _⊓_)
open import Data.Nat.Properties using (+-distribˡ-⊓; +-distribʳ-⊓; ⊓-comm; ⊓-idem; ⊓-isSemigroup; +-0-isMonoid; ⊓-zeroʳ; m≥n⇒m⊓n≡n; m⊓n≡n⇒n≤m)
open import Algebra.Bundles using (Semiring; IdempotentSemiring)
open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Relation.Binary.PropositionalEquality

-- min_{i ≤ n} f(i).
min : ∀ {n} → (Fin (suc n) → ℕ) → ℕ
min {zero} f = f F.zero
min {suc n} f = f F.zero ⊓ min (λ i → f (F.suc i))

min-cong : ∀ {n} {f g : Fin (suc n) → ℕ} → (∀ i → f i ≡ g i) → min f ≡ min g
min-cong {zero} e = e F.zero
min-cong {suc n} e = cong₂ _⊓_ (e F.zero) (min-cong (λ i → e (F.suc i)))

------------------------------------------------------------------------
-- ℕ with ∞, minimum as sum and + as product, is an idempotent semiring

open import Algebra.AdjoinZero ⊓-isSemigroup ⊓-comm +-0-isMonoid (+-distribˡ-⊓ , λ a b c → +-distribʳ-⊓ a b c)
  using (semiring; [_]; ∙; _≈∙_; ≈∙-refl; [≈]-injective)

-- The new element ∙ is ∞, the zero of the semiring; its one is 0.
minPlus : IdempotentSemiring _ _
minPlus = record
  { isIdempotentSemiring = record
    { isSemiring = Semiring.isSemiring semiring
    ; +-idem = λ { [ x ] → [ ⊓-idem x ] ; ∙ → ≈∙-refl refl } } }

open import Matrix.EnrichedCategory minPlus as ∞ using (sum; sum-cong-≋; _·_; _≋_; IsEnriched)
open Semiring semiring using () renaming (sym to ∞-sym; trans to ∞-trans; +-cong to ∞-+-cong; *-cong to ∞-*-cong; refl to ∞-refl)
open import Algebra.Properties.CommutativeMonoid.Sum (Semiring.+-commutativeMonoid semiring) using (∑-distrib-+)

-- A nonempty minimum is a sum in this semiring. The laws of min below are
-- the laws of finite sums, read through this equation.
min-sum : ∀ {n} (f : Fin (suc n) → ℕ) → [ min f ] ≈∙ sum (λ i → [ f i ])
min-sum {zero} f = ∞-refl
min-sum {suc n} f = ∞-+-cong ∞-refl (min-sum (λ i → f (F.suc i)))

private
  via : ∀ {a b : ℕ} {x y} → [ a ] ≈∙ x → x ≈∙ y → [ b ] ≈∙ y → a ≡ b
  via p e q = [≈]-injective (∞-trans p (∞-trans e (∞-sym q)))

  min₂-sum : ∀ {m n} (f : Fin (suc m) → Fin (suc n) → ℕ) → [ min (λ i → min (f i)) ] ≈∙ sum (λ i → sum (λ j → [ f i j ]))
  min₂-sum {m} f = ∞-trans (min-sum (λ i → min (f i))) (sum-cong-≋ {suc m} {λ i → [ min (f i) ]} {λ i → sum (λ j → [ f i j ])} (λ i → min-sum (f i)))

min-+ˡ : ∀ {n} a (f : Fin (suc n) → ℕ) → a + min f ≡ min (λ i → a + f i)
min-+ˡ a f = via (∞-*-cong ∞-refl (min-sum f)) (∞.*-distribˡ-sum [ a ] (λ i → [ f i ])) (min-sum (λ i → a + f i))

min-+ʳ : ∀ {n} a (f : Fin (suc n) → ℕ) → min f + a ≡ min (λ i → f i + a)
min-+ʳ a f = via (∞-*-cong (min-sum f) ∞-refl) (∞.*-distribʳ-sum [ a ] (λ i → [ f i ])) (min-sum (λ i → f i + a))

min-⊓ : ∀ {n} (f g : Fin (suc n) → ℕ) → min (λ i → f i ⊓ g i) ≡ min f ⊓ min g
min-⊓ f g = via (min-sum (λ i → f i ⊓ g i)) (∑-distrib-+ (λ i → [ f i ]) (λ i → [ g i ])) (∞-+-cong (min-sum f) (min-sum g))

min-swap : ∀ {m n} (f : Fin (suc m) → Fin (suc n) → ℕ) → min (λ i → min (f i)) ≡ min (λ j → min (λ i → f i j))
min-swap f = via (min₂-sum f) (∞.∑-comm (λ i j → [ f i j ])) (min₂-sum (λ j i → f i j))

Matrix : ℕ → Set
Matrix n = Fin (suc n) → Fin (suc n) → ℕ

_⊗_ : ∀ {n} → Matrix n → Matrix n → Matrix n
(A ⊗ B) i j = min (λ k → A i k + B k j)

-- A matrix with finite entries, over the semiring.
fin : ∀ {n} → Matrix n → ∞.Matrix (suc n) (suc n)
fin A i j = [ A i j ]

fin-⊗ : ∀ {n} (A B : Matrix n) → fin (A ⊗ B) ≋ fin A · fin B
fin-⊗ A B i j = min-sum (λ k → A i k + B k j)

⊗-assoc : ∀ {n} (A B C : Matrix n) i j → ((A ⊗ B) ⊗ C) i j ≡ (A ⊗ (B ⊗ C)) i j
⊗-assoc A B C i j = via (∞-trans (fin-⊗ (A ⊗ B) C i j) (∞.·-cong {A = fin (A ⊗ B)} {fin A · fin B} {fin C} (fin-⊗ A B) ∞.≋-refl i j))
  (∞.·-assoc (fin A) (fin B) (fin C) i j)
  (∞-trans (fin-⊗ A (B ⊗ C) i j) (∞.·-cong {A = fin A} {B = fin (B ⊗ C)} {fin B · fin C} ∞.≋-refl (fin-⊗ B C) i j))

------------------------------------------------------------------------
-- Powers are shortest walks of fixed length:
--   A^(k+1)(i, j) = min over v ∈ V^k of A(i, v₁) + A(v₁, v₂) + ⋯ + A(v_k, j)   (`power-walks`).

open import Data.Vec.Base using (Vec; []; _∷_)

-- A^(k+1), by A^(k+2) = A ⊗ A^(k+1).
power : ∀ {n} → Matrix n → ℕ → Matrix n
power A zero = A
power A (suc k) = A ⊗ power A k

-- Weight of the walk i → v₁ → ⋯ → v_k → j.
weight : ∀ {n k} → Matrix n → Fin (suc n) → Vec (Fin (suc n)) k → Fin (suc n) → ℕ
weight A i [] j = A i j
weight A i (a ∷ v) j = A i a + weight A a v j

-- Minimum over all intermediate-vertex sequences of length k.
minV : ∀ {n} k → (Vec (Fin (suc n)) k → ℕ) → ℕ
minV zero f = f []
minV (suc k) f = min (λ a → minV k (λ v → f (a ∷ v)))

fin-power : ∀ {n} (A : Matrix n) k → fin (power A k) ≋ (fin A ∞.^ k) · fin A
fin-power A zero = ∞.≋-sym (∞.·-identityˡ (fin A))
fin-power A (suc k) i j = ∞-trans (fin-⊗ A (power A k) i j)
  (∞-trans (∞.·-cong {A = fin A} {B = fin (power A k)} {(fin A ∞.^ k) · fin A} ∞.≋-refl (fin-power A k) i j)
    (∞-sym (∞.·-assoc (fin A) (fin A ∞.^ k) (fin A) i j)))

private
  minV-sum : ∀ {n} k (f : Vec (Fin (suc n)) k → ℕ) → [ minV k f ] ≈∙ ∞.sumV k (λ v → [ f v ])
  minV-sum zero f = ∞-refl
  minV-sum {n} (suc k) f = ∞-trans (min-sum (λ a → minV k (λ v → f (a ∷ v))))
    (sum-cong-≋ {suc n} {λ a → [ minV k (λ v → f (a ∷ v)) ]} {λ a → ∞.sumV k (λ v → [ f (a ∷ v) ])} (λ a → minV-sum k (λ v → f (a ∷ v))))

  fin-weight : ∀ {n k} (A : Matrix n) i (v : Vec (Fin (suc n)) k) j → [ weight A i v j ] ≈∙ ∞.weight (fin A) (fin A) i v j
  fin-weight A i [] j = ∞-refl
  fin-weight A i (a ∷ v) j = ∞-*-cong ∞-refl (fin-weight A a v j)

-- The walk theorem for matrices over any semiring (Matrix.Walks), read in ℕ.
power-walks : ∀ {n} (A : Matrix n) k i j → power A k i j ≡ minV k (λ v → weight A i v j)
power-walks A k i j = via (fin-power A k i j) (∞.power-walks (fin A) (fin A) k i j)
  (∞-trans (minV-sum k (λ v → weight A i v j)) (∞.sumV-cong k {λ v → [ weight A i v j ]} {λ v → ∞.weight (fin A) (fin A) i v j} (λ v → fin-weight A i v j)))

-- The minimum is below every entry (`min-≤`). With zero-weight loops
-- (A(i, i) = 0) longer walks are never heavier: A^(k+2) ≤ A^(k+1)
-- (`power-mono`), since a walk may pause at its start.
open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (m⊓n≤m; m⊓n≤n; ≤-trans; ≤-refl; ≤-reflexive)

min-≤ : ∀ {n} (f : Fin (suc n) → ℕ) i → min f ≤ f i
min-≤ {zero} f F.zero = ≤-refl
min-≤ {suc n} f F.zero = m⊓n≤m (f F.zero) _
min-≤ {suc n} f (F.suc i) = ≤-trans (m⊓n≤n (f F.zero) _) (min-≤ (λ k → f (F.suc k)) i)

power-mono : ∀ {n} (A : Matrix n) → (∀ i → A i i ≡ 0) → ∀ k i j → power A (suc k) i j ≤ power A k i j
power-mono A loops k i j = ≤-trans (min-≤ (λ a → A i a + power A k a j) i) (≤-reflexive (cong (_+ power A k i j) (loops i)))

-- Powers compose: A^(a+b+2) = A^(a+1) ⊗ A^(b+1) (`power-+`), so shortest
-- walks of length 2ᵏ can be computed by k min-plus squarings.
power-+ : ∀ {n} (A : Matrix n) a b i j → power A (suc (a ℕ.+ b)) i j ≡ (power A a ⊗ power A b) i j
power-+ A zero b i j = refl
power-+ A (suc a) b i j = trans (min-cong (λ k → cong (A i k ℕ.+_) (power-+ A a b k j))) (sym (⊗-assoc A (power A a) (power A b) i j))

------------------------------------------------------------------------
-- A finite distance is a category enriched in (min, +)

IsDistance : ∀ {n} → Matrix n → Set
IsDistance d = (∀ i → d i i ≡ 0) × (∀ i k j → d i j ≤ d i k + d k j)

distance⇒enriched : ∀ {n} {d : Matrix n} → IsDistance d → IsEnriched (fin d)
distance⇒enriched (loop , triangle) = record
  { identity = λ i → [ sym (loop i) ]
  ; compose = λ i k j → [ m≥n⇒m⊓n≡n (triangle i k j) ] }

enriched⇒distance : ∀ {n} {d : Matrix n} → IsEnriched (fin d) → IsDistance d
enriched⇒distance e = (λ i → sym ([≈]-injective (IsEnriched.identity e i)))
  , (λ i k j → m⊓n≡n⇒n≤m ([≈]-injective (IsEnriched.compose e i k j)))

------------------------------------------------------------------------
-- Shortest walks

-- 0 is the greatest element for ⊑, since every weight is at least 0.
bounded : ∀ x → x ∞.⊑ [ 0 ]
bounded ∙ = ∞-refl
bounded [ x ] = [ ⊓-zeroʳ x ]

open import Matrix.ShortWalks minPlus bounded using (power-isFree)

-- On n + 1 vertices, walks of n + 1 steps already give the shortest distances:
-- with a zero diagonal, power A n is the free enriched category on A.
shortest-isFree : ∀ {n} (A : Matrix n) → (∀ i → A i i ≡ 0) → ∞.IsFree (fin A) (fin (power A n))
shortest-isFree {n} A zeros = ∞.IsFree-≋ {A = fin A} {C} {fin (power A n)}
  (∞.≋-sym (∞.≋-trans (fin-power A n) (∞.absorbs {A = fin A} {C} loops (∞.IsFree.enriched free) (∞.IsFree.unit free)))) free
  where
  C = fin A ∞.^ n
  loops : ∀ i → [ 0 ] ∞.⊑ fin A i i
  loops i = [ sym (zeros i) ]
  free = power-isFree (fin A) loops

-- In terms of numbers: power A n is a distance, at most A, and at least every
-- distance that is at most A.
shortest-distance : ∀ {n} (A : Matrix n) → (∀ i → A i i ≡ 0) → IsDistance (power A n)
shortest-distance A zeros = enriched⇒distance (∞.IsFree.enriched (shortest-isFree A zeros))

shortest-≤ : ∀ {n} (A : Matrix n) → (∀ i → A i i ≡ 0) → ∀ i j → power A n i j ≤ A i j
shortest-≤ A zeros i j = m⊓n≡n⇒n≤m ([≈]-injective (∞.IsFree.unit (shortest-isFree A zeros) i j))

shortest-greatest : ∀ {n} (A d : Matrix n) → (∀ i → A i i ≡ 0) → IsDistance d → (∀ i j → d i j ≤ A i j) → ∀ i j → d i j ≤ power A n i j
shortest-greatest A d zeros dist below i j = m⊓n≡n⇒n≤m ([≈]-injective
  (∞.IsFree.least (shortest-isFree A zeros) (distance⇒enriched dist) (λ i j → [ m≥n⇒m⊓n≡n (below i j) ]) i j))

private
  -- A 2-vertex example: edge weights 0→1 = 3, 1→0 = 1, loops 0.
  W : Matrix 1
  W F.zero F.zero = 0
  W F.zero (F.suc F.zero) = 3
  W (F.suc F.zero) F.zero = 1
  W (F.suc F.zero) (F.suc F.zero) = 0

  _ : (W ⊗ W) (F.suc F.zero) (F.suc F.zero) ≡ 0
  _ = refl
  _ : (W ⊗ W) F.zero (F.suc F.zero) ≡ 3
  _ = refl
