{-# OPTIONS --safe --without-K #-}
-- Conservation of resources under spending and delegation.
--
-- Budgets live in an ordered commutative monoid (M, ∙, ε, ≤): ≤ is a
-- preorder compatible with ≈ and ∙ is monotone (`OrderedMonoid`).
-- Examples: (ℕ, +, 0, ≤) (`ℕ-ordered`) and componentwise products, i.e.
-- vectors of budgets (`product`).
-- A state is a consumed amount c and a list of allocations b₁, …, b_k;
-- its mass is c ∙ Σ bᵢ. Two moves (`Step`):
--   * spend d from an allocation d ∙ r: it becomes r and c becomes c ∙ d;
--     the split d ∙ r is part of the move, so no subtraction occurs;
--   * delegate an allocation b to children with Σ children ≤ b (any
--     number of children, including none).
-- Spending keeps the mass (`spend-mass`), delegation does not increase
-- it (`delegate-mass`), so along any finite sequence of moves the mass
-- does not increase (`conservation`) and the invariant mass ≤ B is
-- preserved (`invariant`). Sequential composition of grades is monotone
-- (`total-mono`).
-- Elementary; motivated by budget delegation in capability systems.
module Algebra.ResourceAccounting where

open import Level using (Level; _⊔_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅_) renaming (ε to done)
open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using ([]; _∷_)

record OrderedMonoid c ℓ ℓ′ : Set (Level.suc (c ⊔ ℓ ⊔ ℓ′)) where
  field
    commutativeMonoid : CommutativeMonoid c ℓ
  open CommutativeMonoid commutativeMonoid public
  infix 4 _≤_
  field
    _≤_ : Carrier → Carrier → Set ℓ′
    ≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y
    ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    ∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → x ∙ u ≤ y ∙ v

module Accounting {c ℓ ℓ′} (O : OrderedMonoid c ℓ ℓ′) where
  open OrderedMonoid O
  open import Algebra.Solver.CommutativeMonoid commutativeMonoid using (prove; var; _⊕_)

  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl = ≤-reflexive refl

  total : List Carrier → Carrier
  total [] = ε
  total (b ∷ bs) = b ∙ total bs

  total-++ : ∀ xs ys → total (xs ++ ys) ≈ total xs ∙ total ys
  total-++ [] ys = sym (identityˡ _)
  total-++ (x ∷ xs) ys = trans (∙-cong refl (total-++ xs ys)) (sym (assoc x (total xs) (total ys)))

  record State : Set c where
    constructor ⟨_,_⟩
    field
      consumed : Carrier
      allocations : List Carrier
  open State public

  mass : State → Carrier
  mass s = consumed s ∙ total (allocations s)

  data Step : State → State → Set (c ⊔ ℓ′) where
    spend : ∀ c pre post d r → Step ⟨ c , pre ++ (d ∙ r) ∷ post ⟩ ⟨ c ∙ d , pre ++ r ∷ post ⟩
    delegate : ∀ c pre post b children → total children ≤ b →
      Step ⟨ c , pre ++ b ∷ post ⟩ ⟨ c , pre ++ children ++ post ⟩

  -- Mass of a state with one allocation singled out.
  private
    focus : ∀ c pre x post → mass ⟨ c , pre ++ x ∷ post ⟩ ≈ c ∙ (total pre ∙ (x ∙ total post))
    focus c pre x post = ∙-cong refl (total-++ pre (x ∷ post))

  spend-mass : ∀ c pre post d r → mass ⟨ c ∙ d , pre ++ r ∷ post ⟩ ≈ mass ⟨ c , pre ++ (d ∙ r) ∷ post ⟩
  spend-mass c pre post d r = trans (focus (c ∙ d) pre r post) (trans
    (let _·_ = _⊕_ ; C = var zero ; D = var (suc zero) ; P = var (suc (suc zero))
         R = var (suc (suc (suc zero))) ; Q = var (suc (suc (suc (suc zero)))) in
     prove 5 ((C · D) · (P · (R · Q))) (C · (P · ((D · R) · Q)))
       (c ∷ d ∷ total pre ∷ r ∷ total post ∷ []))
    (sym (focus c pre (d ∙ r) post)))

  delegate-mass : ∀ c pre post b children → total children ≤ b →
    mass ⟨ c , pre ++ children ++ post ⟩ ≤ mass ⟨ c , pre ++ b ∷ post ⟩
  delegate-mass c pre post b children le = ≤-trans (≤-reflexive (∙-cong refl
      (trans (total-++ pre (children ++ post)) (∙-cong refl (total-++ children post)))))
    (≤-trans (∙-mono ≤-refl (∙-mono ≤-refl (∙-mono le ≤-refl))) (≤-reflexive (sym (focus c pre b post))))

  step-mass : ∀ {s t} → Step s t → mass t ≤ mass s
  step-mass (spend c pre post d r) = ≤-reflexive (spend-mass c pre post d r)
  step-mass (delegate c pre post b children le) = delegate-mass c pre post b children le

  conservation : ∀ {s t} → Star Step s t → mass t ≤ mass s
  conservation done = ≤-refl
  conservation (st ◅ sts) = ≤-trans (conservation sts) (step-mass st)

  invariant : ∀ {B s t} → Star Step s t → mass s ≤ B → mass t ≤ B
  invariant sts le = ≤-trans (conservation sts) le

  -- Weakening: componentwise smaller grades compose to a smaller total.
  data _≤*_ : List Carrier → List Carrier → Set (c ⊔ ℓ′) where
    [] : [] ≤* []
    _∷_ : ∀ {x y xs ys} → x ≤ y → xs ≤* ys → (x ∷ xs) ≤* (y ∷ ys)

  total-mono : ∀ {xs ys} → xs ≤* ys → total xs ≤ total ys
  total-mono [] = ≤-refl
  total-mono (h ∷ hs) = ∙-mono h (total-mono hs)

------------------------------------------------------------------------
-- Instances.

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (_≡_)

ℕ-ordered : OrderedMonoid _ _ _
ℕ-ordered = record
  { commutativeMonoid = ℕP.+-0-commutativeMonoid
  ; _≤_ = ℕ._≤_
  ; ≤-reflexive = ℕP.≤-reflexive
  ; ≤-trans = ℕP.≤-trans
  ; ∙-mono = ℕP.+-mono-≤ }

-- Componentwise order on pairs of budgets.
product : ∀ {c₁ ℓ₁ ℓ₁′ c₂ ℓ₂ ℓ₂′} → OrderedMonoid c₁ ℓ₁ ℓ₁′ → OrderedMonoid c₂ ℓ₂ ℓ₂′ → OrderedMonoid _ _ _
product O P = record
  { commutativeMonoid = DP.commutativeMonoid (OrderedMonoid.commutativeMonoid O) (OrderedMonoid.commutativeMonoid P)
  ; _≤_ = λ x y → OrderedMonoid._≤_ O (proj₁ x) (proj₁ y) × OrderedMonoid._≤_ P (proj₂ x) (proj₂ y)
  ; ≤-reflexive = λ e → OrderedMonoid.≤-reflexive O (proj₁ e) , OrderedMonoid.≤-reflexive P (proj₂ e)
  ; ≤-trans = λ a b → OrderedMonoid.≤-trans O (proj₁ a) (proj₁ b) , OrderedMonoid.≤-trans P (proj₂ a) (proj₂ b)
  ; ∙-mono = λ a b → OrderedMonoid.∙-mono O (proj₁ a) (proj₁ b) , OrderedMonoid.∙-mono P (proj₂ a) (proj₂ b) }
  where import Algebra.Construct.DirectProduct as DP
