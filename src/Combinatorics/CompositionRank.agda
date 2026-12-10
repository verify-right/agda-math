{-# OPTIONS --safe --without-K #-}
-- Table-driven rank and unrank for bounded compositions.
--
-- For radices ws = w₀, …, w_{n−1} and digit sum s, `MixedComposition.layer`
-- ranks the words of `Layer ws s` into Fin (C ws s). Fin is unary and C
-- recomputes counts recursively, so that bijection cannot be executed for
-- parameters such as C(4, 64, 133) ≈ 2.4·10³³. Here:
--   * `rows ws` tabulates C over every suffix of ws for sums 0, …, S
--     (one row per suffix, each built from the next; `count-correct`);
--   * `rankℕ` and `unrankℕ` work on natural numbers (compiled to
--     arbitrary-precision integers) and only look counts up in the table;
--   * `rank-equiv`: toℕ (rank l) = rankℕ l, and
--     `unrank-equiv`: unrankℕ (toℕ i) = just (unrank i), for s ≤ S;
--   * hence both inverse laws for the fast functions (`unrank-rankℕ`,
--     `rank-unrankℕ`).
-- Unions of layers are ranked by adding the sizes of the earlier layers
-- (`union-rankℕ`, `union-rank-equiv`).
-- Source: ePrint 2025/1332, Section 2.1 (encoding to layers);
--   ePrint 2023/850, Section 3.1.
open import Data.Nat.Base using (ℕ)
module Combinatorics.CompositionRank (S : ℕ) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties as ℕP using (_≟_; _≤?_; _<?_)
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ<n)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality
open import Function.Bundles using (Inverse)
open import Counting.Blocks using (total; offset; rank-value; total-cong)
import Counting.Blocks as Blocks
open import Combinatorics.BoundedComposition using (Guard)
open import Combinatorics.MixedComposition using (Word; digits; Layer; C; layer)
import Combinatorics.MixedComposition

rank : ∀ {ws s} → Layer ws s → Fin (C ws s)
rank {ws} {s} = Inverse.to (layer ws s)

unrank : ∀ {ws s} → Fin (C ws s) → Layer ws s
unrank {ws} {s} = Inverse.from (layer ws s)

------------------------------------------------------------------------
-- Tables.

data Rows : List ℕ → Set where
  [] : Rows []
  _∷_ : ∀ {w ws} → Vec ℕ (suc S) → Rows ws → Rows (w ∷ ws)

-- C ws t, read from the table (0 for t > S).
count : ∀ {ws} → Rows ws → ℕ → ℕ
count [] t = Guard (t ≟ 0) 1
count (r ∷ _) t with t <? suc S
... | yes t≤S = lookup r (fromℕ< t≤S)
... | no _ = 0

-- The row for w ∷ ws, from the table of ws (passed once, so shared).
push : ∀ {w ws} → Rows ws → Rows (w ∷ ws)
push {w} R = tabulate (λ s → total (λ (j : Fin w) → Guard (toℕ j ≤? toℕ s) (count R (toℕ s ∸ toℕ j)))) ∷ R

rows : ∀ ws → Rows ws
rows [] = []
rows (w ∷ ws) = push (rows ws)

private
  guard-yes : ∀ {p} {P : Set p} (d : Dec P) k → P → Guard d k ≡ k
  guard-yes (yes _) k _ = refl
  guard-yes (no ¬p) k p = ⊥-elim (¬p p)

  guard-cong : ∀ {p} {P : Set p} (d : Dec P) {k k′} → (P → k ≡ k′) → Guard d k ≡ Guard d k′
  guard-cong (yes p) e = e p
  guard-cong (no _) e = refl

count-correct : ∀ ws t → t ≤ S → count (rows ws) t ≡ C ws t
count-correct [] t _ = refl
count-correct (w ∷ ws) t t≤S with t <? suc S
... | no t≰S = ⊥-elim (t≰S (s≤s t≤S))
... | yes lt = trans (lookup∘tabulate (λ (s : Fin (suc S)) → total (λ (j : Fin w) → Guard (toℕ j ≤? toℕ s) (count (rows ws) (toℕ s ∸ toℕ j)))) (fromℕ< lt)) (trans (cong (λ u → total (λ (j : Fin w) → Guard (toℕ j ≤? u) (count (rows ws) (u ∸ toℕ j)))) (toℕ-fromℕ< lt))
    (total-cong {w} λ j → guard-cong (toℕ j ≤? t) λ _ → count-correct ws (t ∸ toℕ j) (ℕP.≤-trans (ℕP.m∸n≤m t (toℕ j)) t≤S)))

------------------------------------------------------------------------
-- Fast rank.

-- g 0 + … + g (k − 1).
off : (ℕ → ℕ) → ℕ → ℕ
off g zero = 0
off g (suc k) = g 0 + off (λ j → g (suc j)) k

rankℕ : ∀ {ws} → Rows ws → Word ws → ℕ → ℕ
rankℕ [] _ s = 0
rankℕ (r ∷ R) (x , xs) s = off (λ j → count R (s ∸ j)) (toℕ x) + rankℕ R xs (s ∸ toℕ x)

private
  off-eq : ∀ {k} (g : ℕ → ℕ) (b : Fin k → ℕ) (y : Fin k) → (∀ (j : Fin k) → toℕ j < toℕ y → g (toℕ j) ≡ b j) →
    off g (toℕ y) ≡ offset b y
  off-eq g b Fin.zero h = refl
  off-eq g b (Fin.suc y) h = cong₂ _+_ (h Fin.zero (s≤s z≤n))
    (off-eq (λ j → g (suc j)) (λ j → b (Fin.suc j)) y (λ j lt → h (Fin.suc j) (s≤s lt)))

  -- The table sum before digit x is the offset of the guarded blocks.
  off-offset : ∀ {w ws} s (x : Fin w) → toℕ x ≤ s → s ≤ S →
    off (λ j → count (rows ws) (s ∸ j)) (toℕ x) ≡ offset (λ (j : Fin w) → Guard (toℕ j ≤? s) (C ws (s ∸ toℕ j))) x
  off-offset {w} {ws} s x x≤s s≤S = off-eq _ _ x λ j j<x →
    trans (count-correct ws (s ∸ toℕ j) (ℕP.≤-trans (ℕP.m∸n≤m s (toℕ j)) s≤S))
      (sym (guard-yes (toℕ j ≤? s) _ (ℕP.≤-trans (ℕP.<⇒≤ j<x) x≤s)))

  guard-from : ∀ {p} {P : Set p} (d : Dec P) k irr (a : P) (j : Fin k) →
    toℕ (Inverse.from (Combinatorics.MixedComposition.guard d k irr) (a , j)) ≡ toℕ j
  guard-from (yes _) k irr a j = refl
  guard-from (no ¬a) k irr a j = ⊥-elim (¬a a)

  rest-sum : ∀ {w ws s} (x : Fin w) (xs : Word ws) → toℕ x + digits xs ≡ s → digits xs ≡ s ∸ toℕ x
  rest-sum x xs e = trans (sym (ℕP.m+n∸m≡n (toℕ x) (digits xs))) (cong (_∸ toℕ x) e)

  digit-bound : ∀ {w ws s} (x : Fin w) (xs : Word ws) → toℕ x + digits xs ≡ s → toℕ x ≤ s
  digit-bound x xs e = subst (toℕ x ≤_) e (ℕP.m≤m+n (toℕ x) (digits xs))

-- The fast rank agrees with the checked bijection.
rank-equiv : ∀ ws s (l : Layer ws s) → s ≤ S → toℕ (rank l) ≡ rankℕ (rows ws) (proj₁ l) s
rank-equiv [] .0 (tt , refl) _ = refl
rank-equiv (w ∷ ws) s ((x , xs) , e) s≤S =
  trans (rank-value (λ (j : Fin w) → Guard (toℕ j ≤? s) (C ws (s ∸ toℕ j)))
           (x , Inverse.from (Combinatorics.MixedComposition.guard (toℕ x ≤? s) (C ws (s ∸ toℕ x)) ℕP.≤-irrelevant)
                  (digit-bound x xs e , rank {ws} {s ∸ toℕ x} (xs , rest-sum x xs e))))
    (cong₂ _+_ (sym (off-offset {w} {ws} s x (digit-bound x xs e) s≤S))
      (trans (guard-from (toℕ x ≤? s) (C ws (s ∸ toℕ x)) ℕP.≤-irrelevant _ _)
        (trans (cong (λ q → toℕ (rank {ws} {s ∸ toℕ x} (xs , q))) (ℕP.≡-irrelevant _ _))
          (rank-equiv ws (s ∸ toℕ x) (xs , rest-sum x xs e) (ℕP.≤-trans (ℕP.m∸n≤m s (toℕ x)) s≤S)))))

------------------------------------------------------------------------
-- Fast unrank.

-- The first j with i < g 0 + … + g j, and the remainder i − (g 0 + … + g (j−1)).
pick : ∀ w → (ℕ → ℕ) → ℕ → Maybe (Fin w × ℕ)
pick zero g i = nothing
pick (suc w) g i = choose (i <? g 0)
  where
  choose : Dec (i < g 0) → Maybe (Fin (suc w) × ℕ)
  choose (yes _) = just (Fin.zero , i)
  choose (no _) = Data.Maybe.Base.map (λ (j , r) → Fin.suc j , r) (pick w (λ j → g (suc j)) (i ∸ g 0))
    where import Data.Maybe.Base

private
  extend : ∀ {w ws} → Fin w → Maybe (Word ws) → Maybe (Word (w ∷ ws))
  extend x nothing = nothing
  extend x (just xs) = just (x , xs)

  continue : ∀ {w ws} → Rows ws → ℕ → Maybe (Fin w × ℕ) → (ℕ → ℕ → Maybe (Word ws)) → Maybe (Word (w ∷ ws))
  continue R s nothing k = nothing
  continue R s (just (x , i)) k = extend x (k (s ∸ toℕ x) i)

unrankℕ : ∀ {ws} → Rows ws → ℕ → ℕ → Maybe (Word ws)
unrankℕ [] s i = just tt
unrankℕ {w ∷ ws} (r ∷ R) s i = continue R s (pick w (λ j → count R (s ∸ j)) i) (unrankℕ R)

private
  pick-exact : ∀ {w} (g : ℕ → ℕ) (x : Fin w) r → r < g (toℕ x) → pick w g (off g (toℕ x) + r) ≡ just (x , r)
  pick-exact {suc w} g Fin.zero r lt with r <? g 0
  ... | yes _ = refl
  ... | no ¬lt = ⊥-elim (¬lt lt)
  pick-exact {suc w} g (Fin.suc x) r lt with (g 0 + off (λ j → g (suc j)) (toℕ x) + r) <? g 0
  ... | yes big = ⊥-elim (ℕP.<-irrefl refl (ℕP.<-≤-trans big (ℕP.≤-trans (ℕP.m≤m+n (g 0) _) (ℕP.≤-reflexive (sym (ℕP.+-assoc (g 0) _ r))))))
  ... | no _ = trans (cong (λ i → Data.Maybe.Base.map (λ (j , r) → Fin.suc j , r) (pick w (λ j → g (suc j)) i))
                   (trans (cong (_∸ g 0) (ℕP.+-assoc (g 0) _ r)) (ℕP.m+n∸m≡n (g 0) _)))
                 (cong (Data.Maybe.Base.map (λ (j , r) → Fin.suc j , r)) (pick-exact (λ j → g (suc j)) x r lt))
    where import Data.Maybe.Base

-- unrankℕ inverts rankℕ on every layer word.
round-trip : ∀ ws s (l : Layer ws s) → s ≤ S → unrankℕ (rows ws) s (rankℕ (rows ws) (proj₁ l) s) ≡ just (proj₁ l)
round-trip [] s (tt , _) _ = refl
round-trip (w ∷ ws) s ((x , xs) , e) s≤S =
  trans (cong (λ p → continue (rows ws) s p (unrankℕ (rows ws))) (pick-exact (λ j → count (rows ws) (s ∸ j)) x rest small))
    (cong (extend x) (round-trip ws (s ∸ toℕ x) (xs , rest-sum x xs e) t≤S))
  where
  t≤S = ℕP.≤-trans (ℕP.m∸n≤m s (toℕ x)) s≤S
  rest = rankℕ (rows ws) xs (s ∸ toℕ x)
  small : rest < count (rows ws) (s ∸ toℕ x)
  small = subst₂ _<_ (rank-equiv ws (s ∸ toℕ x) (xs , rest-sum x xs e) t≤S) (sym (count-correct ws (s ∸ toℕ x) t≤S))
    (toℕ<n (rank {ws} {s ∸ toℕ x} (xs , rest-sum x xs e)))

-- The fast unrank agrees with the checked bijection.
unrank-equiv : ∀ ws s (i : Fin (C ws s)) → s ≤ S → unrankℕ (rows ws) s (toℕ i) ≡ just (proj₁ (unrank i))
unrank-equiv ws s i s≤S =
  trans (cong (unrankℕ (rows ws) s) (trans (cong toℕ (sym (Inverse.strictlyInverseˡ (layer ws s) i))) (rank-equiv ws s (unrank i) s≤S)))
    (round-trip ws s (unrank i) s≤S)

-- Both inverse laws for the fast functions.
unrank-rankℕ : ∀ ws s (l : Layer ws s) → s ≤ S → unrankℕ (rows ws) s (rankℕ (rows ws) (proj₁ l) s) ≡ just (proj₁ l)
unrank-rankℕ = round-trip

rank-unrankℕ : ∀ ws s (i : Fin (C ws s)) → s ≤ S →
  Data.Maybe.Base.map (λ y → rankℕ (rows ws) y s) (unrankℕ (rows ws) s (toℕ i)) ≡ just (toℕ i)
rank-unrankℕ ws s i s≤S = trans (cong (Data.Maybe.Base.map (λ y → rankℕ (rows ws) y s)) (unrank-equiv ws s i s≤S))
  (cong just (trans (sym (rank-equiv ws s (unrank i) s≤S)) (cong toℕ (Inverse.strictlyInverseˡ (layer ws s) i))))
  where import Data.Maybe.Base

------------------------------------------------------------------------
-- Unions of layers.

open Combinatorics.MixedComposition using (union)

union-rankℕ : ∀ {ws k} → Rows ws → (Fin k → ℕ) → Fin k → Word ws → ℕ
union-rankℕ R t i x = offset (λ i′ → count R (t i′)) i + rankℕ R x (t i)

private
  offset-cong : ∀ {k} {b c : Fin k → ℕ} → (∀ i → b i ≡ c i) → ∀ i → offset b i ≡ offset c i
  offset-cong e Fin.zero = refl
  offset-cong e (Fin.suc i) = cong₂ _+_ (e Fin.zero) (offset-cong (λ j → e (Fin.suc j)) i)

union-rank-equiv : ∀ ws {k} (t : Fin k → ℕ) (i : Fin k) (l : Layer ws (t i)) → (∀ i → t i ≤ S) →
  toℕ (Inverse.to (union ws t) (i , l)) ≡ union-rankℕ (rows ws) t i (proj₁ l)
union-rank-equiv ws t i l bound = trans (rank-value (λ i′ → C ws (t i′)) (i , rank l))
  (cong₂ _+_ (offset-cong (λ i′ → sym (count-correct ws (t i′) (bound i′))) i) (rank-equiv ws (t i) l (bound i)))

-- Locate the layer, then unrank inside it.
pickFin : ∀ k → (Fin k → ℕ) → ℕ → Maybe (Fin k × ℕ)
pickFin zero g i = nothing
pickFin (suc k) g i = choose (i <? g Fin.zero)
  where
  choose : Dec (i < g Fin.zero) → Maybe (Fin (suc k) × ℕ)
  choose (yes _) = just (Fin.zero , i)
  choose (no _) = Data.Maybe.Base.map (λ (j , r) → Fin.suc j , r) (pickFin k (λ j → g (Fin.suc j)) (i ∸ g Fin.zero))
    where import Data.Maybe.Base

select : ∀ {ws k} → Rows ws → (Fin k → ℕ) → Maybe (Fin k × ℕ) → Maybe (Σ (Fin k) (λ _ → Word ws))
select R t nothing = nothing
select R t (just (j , r)) = Data.Maybe.Base.map (j ,_) (unrankℕ R (t j) r)
  where import Data.Maybe.Base

union-unrankℕ : ∀ {ws k} → Rows ws → (Fin k → ℕ) → ℕ → Maybe (Σ (Fin k) (λ _ → Word ws))
union-unrankℕ {k = k} R t i = select R t (pickFin k (λ i′ → count R (t i′)) i)

private
  pickFin-exact : ∀ {k} (g : Fin k → ℕ) (x : Fin k) r → r < g x → pickFin k g (offset g x + r) ≡ just (x , r)
  pickFin-exact {suc k} g Fin.zero r lt with r <? g Fin.zero
  ... | yes _ = refl
  ... | no ¬lt = ⊥-elim (¬lt lt)
  pickFin-exact {suc k} g (Fin.suc x) r lt with (g Fin.zero + offset (λ j → g (Fin.suc j)) x + r) <? g Fin.zero
  ... | yes big = ⊥-elim (ℕP.<-irrefl refl (ℕP.<-≤-trans big (ℕP.≤-trans (ℕP.m≤m+n (g Fin.zero) _) (ℕP.≤-reflexive (sym (ℕP.+-assoc (g Fin.zero) _ r))))))
  ... | no _ = trans (cong (λ i → Data.Maybe.Base.map (λ (j , r) → Fin.suc j , r) (pickFin k (λ j → g (Fin.suc j)) i))
                   (trans (cong (_∸ g Fin.zero) (ℕP.+-assoc (g Fin.zero) _ r)) (ℕP.m+n∸m≡n (g Fin.zero) _)))
                 (cong (Data.Maybe.Base.map (λ (j , r) → Fin.suc j , r)) (pickFin-exact (λ j → g (Fin.suc j)) x r lt))
    where import Data.Maybe.Base

union-round-trip : ∀ ws {k} (t : Fin k → ℕ) (i : Fin k) (l : Layer ws (t i)) → (∀ i → t i ≤ S) →
  union-unrankℕ (rows ws) t (union-rankℕ (rows ws) t i (proj₁ l)) ≡ just (i , proj₁ l)
union-round-trip ws {k} t i l bound =
  trans (cong (select (rows ws) t) (pickFin-exact (λ i′ → count (rows ws) (t i′)) i _ small))
    (cong (Data.Maybe.Base.map (i ,_)) (round-trip ws (t i) l (bound i)))
  where
  import Data.Maybe.Base
  small : rankℕ (rows ws) (proj₁ l) (t i) < count (rows ws) (t i)
  small = subst₂ _<_ (rank-equiv ws (t i) l (bound i)) (sym (count-correct ws (t i) (bound i))) (toℕ<n (rank l))
