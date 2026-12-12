{-# OPTIONS --safe --without-K #-}
-- The adjacency matrix of a zig-zag product.
--
-- Let R be a rotation map on Fin n × Fin d (the big graph) and S one on
-- Fin d × Fin e (the small graph on the port set). The zig-zag product
-- (`Graph.RotationMap.zigZag`; encoded form `zigzag`, `zigzag-agrees`) has
-- vertices (v, k) ∈ Fin n × Fin d,
-- encoded in Fin (n·d), and ports (i, j) ∈ Fin e × Fin e. With
-- B = A_S the adjacency matrix of S,
--   A_zz((v, k), (w, l)) = Σ_{k′} B(k, k′)·[R(v, k′) lands at w]·B(l′, l),
-- where (·, l′) = R(v, k′) (`adjacency-zigzag`): a step moves within the
-- cloud by S (B), across by R, and within the new cloud by S (B). This is
-- the entrywise form of A_zz = B̃·Ã·B̃ with B̃ = I ⊗ B and Ã the permutation
-- matrix of R.
-- Proof: split the port sum over (i, j), separate the indicator of the
-- encoded pair, sum over j, then regroup the sum over i by the value of
-- the first S-move (`regroup`).
-- Reference: O. Reingold, S. Vadhan, A. Wigderson, "Entropy waves, the
-- zig-zag graph product, and new constant-degree expanders", Ann. of
-- Math. 155 (2002), §3 (the matrix form of the zig-zag product).
module Graph.ZigZagAdjacency where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-injective)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality hiding ([_])
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Counting.Finite using (does-⇔; sum-combine)
open import Counting.FreeOrbits using ([_])
open import Counting.ProductInjection using (sum-scaleˡ; sum-scaleʳ)
open import Combinatorics.IndependentDraws ℕP.+-*-commutativeSemiring using (delta)
import Graph.RotationWalkCount as W
import Graph.RotationMap

-- Σᵢ g(f i) = Σ_y #{i : f i = y}·g(y).
regroup : ∀ {a b} (f : Fin a → Fin b) (g : Fin b → ℕ) →
  sum (λ i → g (f i)) ≡ sum (λ y → sum (λ i → [ does (f i ≟ y) ]) * g y)
regroup {a} {b} f g = begin
  sum (λ i → g (f i))
    ≡⟨ sum-cong-≋ {a} (λ i → sym (trans (sum-cong-≋ {b} (λ y → cong (λ t → [ t ] * g y) (does-⇔ sym sym (f i ≟ y) (y ≟ f i))))
                                       (delta (f i) g))) ⟩
  sum (λ i → sum (λ y → [ does (f i ≟ y) ] * g y))
    ≡⟨ ∑-comm {a} {b} _ ⟩
  sum (λ y → sum (λ i → [ does (f i ≟ y) ] * g y))
    ≡⟨ sum-cong-≋ {b} (λ y → sum-scaleʳ (λ i → [ does (f i ≟ y) ]) (g y)) ⟩
  sum (λ y → sum (λ i → [ does (f i ≟ y) ]) * g y) ∎
  where open ≡-Reasoning

module _ {n d e : ℕ} (R : Fin n × Fin d → Fin n × Fin d) (S : Fin d × Fin e → Fin d × Fin e) where

  private
    out : Fin n × Fin d → Fin e × Fin e → Fin (n * d) × Fin (e * e)
    out (v , k) (i , j) =
      combine (proj₁ (R (v , proj₁ (S (k , i))))) (proj₁ (S (proj₂ (R (v , proj₁ (S (k , i)))) , j))) ,
      combine (proj₂ (S (proj₂ (R (v , proj₁ (S (k , i)))) , j))) (proj₂ (S (k , i)))

  -- The zig-zag product on encoded vertices and ports.
  zigzag : Fin (n * d) × Fin (e * e) → Fin (n * d) × Fin (e * e)
  zigzag (x , y) = out (remQuot d x) (remQuot e y)

  B : Fin d → Fin d → ℕ
  B = W.adjacency S

  private
    on-pairs : ∀ v k i j → zigzag (combine v k , combine i j) ≡ out (v , k) (i , j)
    on-pairs v k i j = cong₂ out (remQuot-combine {n} {d} v k) (remQuot-combine {e} {e} i j)

    split-indicator : ∀ (a w : Fin n) (b l : Fin d) →
      [ does (combine a b ≟ combine w l) ] ≡ [ does (a ≟ w) ] * [ does (b ≟ l) ]
    split-indicator a w b l = trans
      (cong [_] (does-⇔ (λ e → combine-injective a b w l e) (λ { (refl , refl) → refl })
        (combine a b ≟ combine w l) ((a ≟ w) ×? (b ≟ l))))
      (both (a ≟ w) (b ≟ l))
      where
      open import Relation.Nullary.Decidable.Core using (_×?_)
      open import Relation.Nullary using (Dec; yes; no)
      both : ∀ {p q} {P : Set p} {Q : Set q} (x : Dec P) (y : Dec Q) → [ does (x ×? y) ] ≡ [ does x ] * [ does y ]
      both (yes _) (yes _) = refl
      both (yes _) (no _) = refl
      both (no _) y = refl

  adjacency-zigzag : ∀ v k w l →
    W.adjacency zigzag (combine v k) (combine w l)
      ≡ sum (λ k′ → B k k′ * ([ does (proj₁ (R (v , k′)) ≟ w) ] * B (proj₂ (R (v , k′))) l))
  adjacency-zigzag v k w l = begin
    sum {e * e} (λ y → [ does (proj₁ (zigzag (combine v k , y)) ≟ combine w l) ])
      ≡⟨ sum-combine e e _ ⟩
    sum {e} (λ i → sum {e} (λ j → [ does (proj₁ (zigzag (combine v k , combine i j)) ≟ combine w l) ]))
      ≡⟨ sum-cong-≋ {e} (λ i → sum-cong-≋ {e} (λ j →
           trans (cong (λ t → [ does (proj₁ t ≟ combine w l) ]) (on-pairs v k i j)) (split-indicator _ w _ l))) ⟩
    sum {e} (λ i → sum {e} (λ j → hit (first i) * [ does (proj₁ (S (port (first i) , j)) ≟ l) ]))
      ≡⟨ sum-cong-≋ {e} (λ i → sum-scaleˡ (hit (first i)) (λ j → [ does (proj₁ (S (port (first i) , j)) ≟ l) ])) ⟩
    sum {e} (λ i → h (first i))
      ≡⟨ regroup first h ⟩
    sum (λ k′ → B k k′ * h k′) ∎
    where
    open ≡-Reasoning
    first : Fin e → Fin d
    first i = proj₁ (S (k , i))
    port : Fin d → Fin d
    port k′ = proj₂ (R (v , k′))
    hit : Fin d → ℕ
    hit k′ = [ does (proj₁ (R (v , k′)) ≟ w) ]
    h : Fin d → ℕ
    h k′ = hit k′ * B (port k′) l

  -- `zigzag` is `Graph.RotationMap.zigZag` on encoded pairs.
  zigzag-agrees : ∀ v k i j →
    zigzag (combine v k , combine i j)
      ≡ (let ((w , l) , (j′ , i′)) = Graph.RotationMap.zigZag R S ((v , k) , (i , j)) in combine w l , combine j′ i′)
  zigzag-agrees v k i j = on-pairs v k i j
