{-# OPTIONS --safe --without-K #-}
-- Warshall's transitive-closure recurrence.
--
-- For a decidable relation R on Fin n, a chain from i to j through the
-- intermediate vertices x₁, …, x_k is R i x₁, R x₁ x₂, …, R x_k j
-- (`Chain`). Warshall's tables
--   W 0 i j       = [i = j] ∨ R i j,
--   W (k + 1) i j = W k i j ∨ (W k i k ∧ W k k j)      (vertex k, if k < n)
-- describe exactly the walks whose intermediate vertices are < k
-- (`sound`, `complete`): such a walk avoiding k has intermediates < k;
-- otherwise cut it at the first and at the last visit of k. Hence W n is
-- the reflexive-transitive closure (`closure-sound`, `closure-complete`).
-- Reference: S. Warshall, A theorem on Boolean matrices, J. ACM 9(1),
--   1962, 11–12.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
module Graph.Warshall {n : ℕ} (R : Fin n → Fin n → Bool) where

open import Data.Nat.Base as ℕ using (zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (toℕ; fromℕ<)
open import Data.Fin.Properties using (_≟_; toℕ-fromℕ<; toℕ-injective; toℕ<n)
open import Data.Bool.Base using (true; false; _∨_; _∧_; T)
open import Data.Bool.Properties using (T-∨; T-∧)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; ∃; ∃₂; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
import Data.Empty
import Data.Unit.Base
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Function.Bundles using (Equivalence)

Edge : Fin n → Fin n → Set
Edge i j = T (R i j)

-- R i x₁, …, R x_k j.
data Chain : Fin n → List (Fin n) → Fin n → Set where
  edge : ∀ {i j} → Edge i j → Chain i [] j
  step : ∀ {i x xs j} → Edge i x → Chain x xs j → Chain i (x ∷ xs) j

-- Walks of length ≥ 0 with all intermediate vertices below k.
Below : ℕ → List (Fin n) → Set
Below k = All (λ x → toℕ x < k)

Walk : ℕ → Fin n → Fin n → Set
Walk k i j = i ≡ j ⊎ ∃ λ xs → Chain i xs j × Below k xs

------------------------------------------------------------------------
-- Gluing and cutting chains.

glue : ∀ {i m j xs ys} → Chain i xs m → Chain m ys j → Chain i (xs ++ m ∷ ys) j
glue (edge e) c = step e c
glue (step e c) c′ = step e (glue c c′)

cut : ∀ {i j m} xs {ys} → Chain i (xs ++ m ∷ ys) j → Chain i xs m × Chain m ys j
cut [] (step e c) = edge e , c
cut (x ∷ xs) (step e c) = let a , b = cut xs c in step e a , b

-- The first visit of m, if any.
first : ∀ (m : Fin n) xs → All (m ≢_) xs ⊎ ∃₂ λ ys zs → xs ≡ ys ++ m ∷ zs × All (m ≢_) ys
first m [] = inj₁ []
first m (x ∷ xs) with m ≟ x
... | yes refl = inj₂ ([] , xs , refl , [])
... | no m≢x with first m xs
...   | inj₁ none = inj₁ (m≢x ∷ none)
...   | inj₂ (ys , zs , refl , fresh) = inj₂ (x ∷ ys , zs , refl , m≢x ∷ fresh)

-- From a chain starting at m, a chain from m to j avoiding m in between,
-- through a suffix of the intermediate vertices (fuel: their number).
last : ∀ fuel {m j} xs → length xs ≤ fuel → Chain m xs j →
  ∃ λ ws → Chain m ws j × All (m ≢_) ws × (∀ {P : Fin n → Set} → All P xs → All P ws)
last fuel {m} xs len c with first m xs
... | inj₁ none = xs , c , none , (λ p → p)
last (suc fuel) {m} .(ys ++ m ∷ zs) len c | inj₂ (ys , zs , refl , _) =
  let ws , c′ , none , sub = last fuel zs (shorter ys zs len) (proj₂ (cut ys c))
  in ws , c′ , none , (λ p → sub (dropAll ys p))
  where
  shorter : ∀ ys zs → length (ys ++ m ∷ zs) ≤ suc fuel → length zs ≤ fuel
  shorter [] zs (s≤s l) = l
  shorter (y ∷ ys) zs (s≤s l) = shorter ys zs (ℕP.m≤n⇒m≤1+n l)
  dropAll : ∀ {P : Fin n → Set} ys → All P (ys ++ m ∷ zs) → All P zs
  dropAll [] (_ ∷ p) = p
  dropAll (y ∷ ys) (_ ∷ p) = dropAll ys p
last zero {m} .(ys ++ m ∷ zs) len c | inj₂ (ys , zs , refl , _) = ⊥-elim (empty ys len)
  where
  empty : ∀ ys → length (ys ++ m ∷ zs) ≤ 0 → Data.Empty.⊥
  empty [] ()
  empty (y ∷ ys) ()

------------------------------------------------------------------------
-- Warshall's tables.

vertex : ∀ k → Dec (k < n)
vertex k = k ℕP.<? n

-- One step: allow vertex k (if it exists) as an intermediate.
extend : ∀ k → Dec (k < n) → (Fin n → Fin n → Bool) → Fin n → Fin n → Bool
extend k (yes k<n) V i j = V i j ∨ (V i (fromℕ< k<n) ∧ V (fromℕ< k<n) j)
extend k (no _) V i j = V i j

W : ℕ → Fin n → Fin n → Bool
W zero i j = does (i ≟ j) ∨ R i j
W (suc k) = extend k (vertex k) (W k)

private
  ∨-in : ∀ {a b} → T a ⊎ T b → T (a ∨ b)
  ∨-in = Equivalence.from T-∨
  ∨-out : ∀ {a b} → T (a ∨ b) → T a ⊎ T b
  ∨-out = Equivalence.to T-∨
  ∧-in : ∀ {a b} → T a × T b → T (a ∧ b)
  ∧-in = Equivalence.from T-∧
  ∧-out : ∀ {a b} → T (a ∧ b) → T a × T b
  ∧-out = Equivalence.to T-∧

  weaken : ∀ {k i j} → Walk k i j → Walk (suc k) i j
  weaken (inj₁ e) = inj₁ e
  weaken (inj₂ (xs , c , b)) = inj₂ (xs , c , All.map ℕP.m<n⇒m<1+n b)

  -- Walks through a vertex m with toℕ m = k.
  through : ∀ {k i m j} → toℕ m ≡ k → Walk k i m → Walk k m j → Walk (suc k) i j
  through _ (inj₁ refl) q = weaken q
  through _ (inj₂ p) (inj₁ refl) = weaken (inj₂ p)
  through {k} eq (inj₂ (xs , c , b)) (inj₂ (ys , c′ , b′)) =
    inj₂ (xs ++ _ ∷ ys , glue c c′ , AllP.++⁺ (All.map ℕP.m<n⇒m<1+n b) (subst (_< suc k) (sym eq) (ℕP.n<1+n k) ∷ All.map ℕP.m<n⇒m<1+n b′))

  below : ∀ {k} (m : Fin n) → toℕ m ≡ k → ∀ {xs} → Below (suc k) xs → All (m ≢_) xs → Below k xs
  below m eq [] [] = []
  below m eq (lt ∷ b) (ne ∷ f) = ℕP.≤∧≢⇒< (ℕP.≤-pred lt) (λ e → ne (toℕ-injective (trans eq (sym e)))) ∷ below m eq b f

  at-vertex : ∀ {k} (k<n : k < n) → toℕ (fromℕ< k<n) ≡ k
  at-vertex k<n = toℕ-fromℕ< k<n

sound : ∀ k i j → T (W k i j) → Walk k i j
sound zero i j t with ∨-out {does (i ≟ j)} t
... | inj₂ e = inj₂ ([] , edge e , [])
... | inj₁ d with i ≟ j
...   | yes eq = inj₁ eq
sound (suc k) i j t = go (vertex k) t
  where
  go : ∀ d → T (extend k d (W k) i j) → Walk (suc k) i j
  go (yes k<n) t with ∨-out {W k i j} t
  ... | inj₁ a = weaken (sound k i j a)
  ... | inj₂ b = let p , q = ∧-out {W k i (fromℕ< k<n)} b in
                 through (at-vertex k<n) (sound k i _ p) (sound k _ j q)
  go (no _) t = weaken (sound k i j t)

complete : ∀ k i j → Walk k i j → T (W k i j)
complete zero i j (inj₁ refl) with i ≟ i
... | yes _ = ∨-in {true} {R i i} (inj₁ Data.Unit.Base.tt)
... | no ne = ⊥-elim (ne refl)
complete zero i j (inj₂ ([] , edge e , [])) = ∨-in {does (i ≟ j)} (inj₂ e)
complete zero i j (inj₂ (x ∷ xs , c , () ∷ _))
complete (suc k) i j w = go (vertex k) w
  where
  go : ∀ d → Walk (suc k) i j → T (extend k d (W k) i j)
  go (no k≮n) (inj₁ refl) = complete k i i (inj₁ refl)
  go (no k≮n) (inj₂ (xs , c , b)) = complete k i j (inj₂ (xs , c , All.tabulate λ {x} _ → ℕP.<-≤-trans (toℕ<n x) (ℕP.≮⇒≥ k≮n)))
  go (yes k<n) (inj₁ refl) = ∨-in {W k i i} (inj₁ (complete k i i (inj₁ refl)))
  go (yes k<n) (inj₂ (xs , c , b)) with first m xs
    where m = fromℕ< k<n
  ... | inj₁ none = ∨-in {W k i j} (inj₁ (complete k i j (inj₂ (xs , c , below (fromℕ< k<n) (at-vertex k<n) b none))))
  ... | inj₂ (ys , zs , refl , fresh) =
    let m = fromℕ< k<n
        c₁ , c₂ = cut ys c
        ws , c₃ , none , sub = last (length zs) zs ℕP.≤-refl c₂
        bys = below m (at-vertex k<n) (AllP.++⁻ˡ ys b) fresh
        bzs = sub (drop₁ (AllP.++⁻ʳ ys b))
    in ∨-in {W k i j} (inj₂ (∧-in (complete k i m (inj₂ (ys , c₁ , bys)) , complete k m j (inj₂ (ws , c₃ , below m (at-vertex k<n) bzs none)))))
    where
    drop₁ : ∀ {P : Fin n → Set} {x xs} → All P (x ∷ xs) → All P xs
    drop₁ (_ ∷ p) = p

-- W n is reachability: every intermediate vertex is below n.
closure-sound : ∀ i j → T (W n i j) → i ≡ j ⊎ ∃ λ xs → Chain i xs j
closure-sound i j t with sound n i j t
... | inj₁ e = inj₁ e
... | inj₂ (xs , c , _) = inj₂ (xs , c)

closure-complete : ∀ i j → i ≡ j ⊎ (∃ λ xs → Chain i xs j) → T (W n i j)
closure-complete i j (inj₁ e) = complete n i j (inj₁ e)
closure-complete i j (inj₂ (xs , c)) = complete n i j (inj₂ (xs , c , All.tabulate (λ {x} _ → toℕ<n x)))
