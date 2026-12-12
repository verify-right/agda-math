{-# OPTIONS --safe --without-K #-}
-- Tensor products of rotation maps.
--
-- For rotation maps R on Fin n × Fin d and R′ on Fin n′ × Fin d′, the
-- tensor product acts coordinatewise on Fin (n·n′) × Fin (d·d′), pairs
-- being encoded by `combine`:
--   (R ⊗ R′)((u, u′), (k, k′)) = ((v, v′), (l, l′))
-- where R(u, k) = (v, l) and R′(u′, k′) = (v′, l′) (`tensor`). Its
-- adjacency matrix is the Kronecker product of the two adjacency matrices:
--   A_{R⊗R′}((u, u′), (v, v′)) = A_R(u, v)·A_{R′}(u′, v′)     (`adjacency-tensor`),
-- and the tensor product of involutions is an involution (`involutive`).
-- Reference: O. Reingold, S. Vadhan, A. Wigderson, "Entropy waves, the
-- zig-zag graph product, and new constant-degree expanders", Ann. of
-- Math. 155 (2002) (tensor product of rotation maps).
module Graph.RotationTensor where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-remQuot; combine-injective)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality hiding ([_])
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Counting.Finite using (does-⇔; sum-combine)
open import Counting.FreeOrbits using ([_])
open import Counting.ProductInjection using (sum-scaleˡ; sum-scaleʳ)
import Graph.RotationWalkCount as W

module _ {n d n′ d′ : ℕ} (R : Fin n × Fin d → Fin n × Fin d) (R′ : Fin n′ × Fin d′ → Fin n′ × Fin d′) where

  tensor : Fin (n * n′) × Fin (d * d′) → Fin (n * n′) × Fin (d * d′)
  tensor (x , y) = out (remQuot n′ x) (remQuot d′ y)
    where
    out : Fin n × Fin n′ → Fin d × Fin d′ → Fin (n * n′) × Fin (d * d′)
    out (u , u′) (k , k′) = combine (proj₁ (R (u , k))) (proj₁ (R′ (u′ , k′))) , combine (proj₂ (R (u , k))) (proj₂ (R′ (u′ , k′)))

  private
    on-pairs : ∀ u u′ k k′ → tensor (combine u u′ , combine k k′)
      ≡ (combine (proj₁ (R (u , k))) (proj₁ (R′ (u′ , k′))) , combine (proj₂ (R (u , k))) (proj₂ (R′ (u′ , k′))))
    on-pairs u u′ k k′ = cong₂ out (remQuot-combine {n} {n′} u u′) (remQuot-combine {d} {d′} k k′)
      where
      out : Fin n × Fin n′ → Fin d × Fin d′ → Fin (n * n′) × Fin (d * d′)
      out (u , u′) (k , k′) = combine (proj₁ (R (u , k))) (proj₁ (R′ (u′ , k′))) , combine (proj₂ (R (u , k))) (proj₂ (R′ (u′ , k′)))

    split-indicator : ∀ (a v : Fin n) (a′ v′ : Fin n′) →
      [ does (combine a a′ ≟ combine v v′) ] ≡ [ does (a ≟ v) ] * [ does (a′ ≟ v′) ]
    split-indicator a v a′ v′ = trans
      (cong [_] (does-⇔ (λ e → combine-injective a a′ v v′ e) (λ { (refl , refl) → refl })
        (combine a a′ ≟ combine v v′) ((a ≟ v) ×? (a′ ≟ v′))))
      (both (a ≟ v) (a′ ≟ v′))
      where
      open import Relation.Nullary.Decidable.Core using (_×?_)
      open import Relation.Nullary using (Dec; yes; no)
      both : ∀ {p q} {P : Set p} {Q : Set q} (x : Dec P) (y : Dec Q) → [ does (x ×? y) ] ≡ [ does x ] * [ does y ]
      both (yes _) (yes _) = refl
      both (yes _) (no _) = refl
      both (no _) y = refl

  adjacency-tensor : ∀ u u′ v v′ →
    W.adjacency tensor (combine u u′) (combine v v′) ≡ W.adjacency R u v * W.adjacency R′ u′ v′
  adjacency-tensor u u′ v v′ = begin
    sum {d * d′} (λ y → [ does (proj₁ (tensor (combine u u′ , y)) ≟ combine v v′) ])
      ≡⟨ sum-combine d d′ _ ⟩
    sum {d} (λ k → sum {d′} (λ k′ → [ does (proj₁ (tensor (combine u u′ , combine k k′)) ≟ combine v v′) ]))
      ≡⟨ sum-cong-≋ {d} (λ k → sum-cong-≋ {d′} (λ k′ →
           trans (cong (λ t → [ does (proj₁ t ≟ combine v v′) ]) (on-pairs u u′ k k′)) (split-indicator _ v _ v′))) ⟩
    sum {d} (λ k → sum {d′} (λ k′ → a k * a′ k′))
      ≡⟨ sum-cong-≋ {d} (λ k → sum-scaleˡ (a k) a′) ⟩
    sum {d} (λ k → a k * sum {d′} a′)
      ≡⟨ sum-scaleʳ a (sum {d′} a′) ⟩
    W.adjacency R u v * W.adjacency R′ u′ v′ ∎
    where
    open ≡-Reasoning
    a : Fin d → ℕ
    a k = [ does (proj₁ (R (u , k)) ≟ v) ]
    a′ : Fin d′ → ℕ
    a′ k′ = [ does (proj₁ (R′ (u′ , k′)) ≟ v′) ]

  involutive : (∀ x → R (R x) ≡ x) → (∀ x → R′ (R′ x) ≡ x) → ∀ z → tensor (tensor z) ≡ z
  involutive inv inv′ (x , y) = begin
    tensor (tensor (x , y))
      ≡⟨ cong tensor (trans (cong₂ (λ s t → tensor (s , t)) (sym (combine-remQuot {n} n′ x)) (sym (combine-remQuot {d} d′ y)))
           (on-pairs (proj₁ (remQuot {n} n′ x)) (proj₂ (remQuot {n} n′ x)) (proj₁ (remQuot {d} d′ y)) (proj₂ (remQuot {d} d′ y)))) ⟩
    tensor (combine (proj₁ r) (proj₁ r′) , combine (proj₂ r) (proj₂ r′))
      ≡⟨ on-pairs (proj₁ r) (proj₁ r′) (proj₂ r) (proj₂ r′) ⟩
    (combine (proj₁ (R r)) (proj₁ (R′ r′)) , combine (proj₂ (R r)) (proj₂ (R′ r′)))
      ≡⟨ cong₂ (λ s t → (combine (proj₁ s) (proj₁ t) , combine (proj₂ s) (proj₂ t))) (inv _) (inv′ _) ⟩
    (combine (proj₁ (remQuot {n} n′ x)) (proj₂ (remQuot {n} n′ x)) , combine (proj₁ (remQuot {d} d′ y)) (proj₂ (remQuot {d} d′ y)))
      ≡⟨ cong₂ _,_ (combine-remQuot {n} n′ x) (combine-remQuot {d} d′ y) ⟩
    (x , y) ∎
    where
    open ≡-Reasoning
    r = R (proj₁ (remQuot {n} n′ x) , proj₁ (remQuot {d} d′ y))
    r′ = R′ (proj₂ (remQuot {n} n′ x) , proj₂ (remQuot {d} d′ y))
