{-# OPTIONS --safe --without-K #-}
-- Dependency sets of functions on finite families of inputs.
--
-- Inputs are families x : Fin n → A; a dependency set is a subset
-- D ⊆ Fin n (stdlib `Data.Fin.Subset`). x and y agree on D when
-- x i ≡ y i for i ∈ D, and f depends only on D (`Depends D f`) when
-- agreement on D forces f x ≡ f y. No function extensionality is used:
-- the definition itself only compares f on agreeing inputs.
--   * `⋃[ J ] D` is the union of the sets D j over j ∈ J, with
--     i ∈ ⋃[ J ] D ⟺ ∃ j ∈ J, i ∈ D j (`⋃⁺`, `⋃⁻`).
--   * `compose`: if output j of g depends on D j and f depends on the
--     intermediate positions J, then f ∘ g depends on ⋃[ J ] D.
--   * `conditional`: if c then f else g depends on D_c ∪ D_f ∪ D_g;
--     `pair` and `fold` aggregate dependencies of pairs and of folds over
--     lists of values by unions.
--   * Dependency matrices (row t = dependencies of output t) compose by
--     Boolean matrix product `_⊙_` (`compose-matrix`), with identity rows
--     ⁅ j ⁆ (`⊙-identityˡ`, `⊙-identityʳ`), associativity (`⊙-assoc`)
--     monotonicity (`⋃-mono`, `⊙-mono`) and distributivity over unions
--     (`⊙-distribˡ-∪`, `⊙-distribʳ-∪`): the relation algebra of finite
--     relations.
-- Elementary; the dependency calculus of information-flow analyses
-- (D. E. Denning, A lattice model of secure information flow, CACM 19(5),
-- 1976).
module Dependency.Composition where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; _∈_; _⊆_; _∪_; ⊥; ⁅_⁆; inside; outside)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻; ∉⊥; x∈⁅x⁆; x∈⁅y⁆⇒x≡y; ⊆-antisym)
open import Data.Vec.Base using (_∷_; here; there)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

private
  variable
    n k l : ℕ

------------------------------------------------------------------------
-- Agreement and dependency.

Agree : ∀ {A : Set} → Subset n → (Fin n → A) → (Fin n → A) → Set
Agree D x y = ∀ i → i ∈ D → x i ≡ y i

Depends : ∀ {A B : Set} → Subset n → ((Fin n → A) → B) → Set
Depends D f = ∀ x y → Agree D x y → f x ≡ f y

agree-mono : ∀ {A : Set} {D E : Subset n} {x y : Fin n → A} → D ⊆ E → Agree E x y → Agree D x y
agree-mono D⊆E a i i∈D = a i (D⊆E i∈D)

depends-mono : ∀ {A B : Set} {D E : Subset n} {f : (Fin n → A) → B} → D ⊆ E → Depends D f → Depends E f
depends-mono D⊆E dep x y a = dep x y (agree-mono D⊆E a)

------------------------------------------------------------------------
-- Unions indexed by a subset.

⋃[_]_ : Subset k → (Fin k → Subset n) → Subset n
⋃[_]_ {zero} _ D = ⊥
⋃[_]_ {suc k} (inside ∷ J) D = D zero ∪ (⋃[ J ] (λ j → D (suc j)))
⋃[_]_ {suc k} (outside ∷ J) D = ⋃[ J ] (λ j → D (suc j))

⋃⁺ : ∀ {J : Subset k} {D : Fin k → Subset n} {i j} → j ∈ J → i ∈ D j → i ∈ ⋃[ J ] D
⋃⁺ {k = suc k} {J = inside ∷ J} {D = D} {j = zero} here i∈ = x∈p∪q⁺ (inj₁ i∈)
⋃⁺ {k = suc k} {J = inside ∷ J} {D = D} {j = suc j} (there j∈) i∈ = x∈p∪q⁺ {p = D zero} (inj₂ (⋃⁺ {J = J} j∈ i∈))
⋃⁺ {k = suc k} {J = outside ∷ J} {D = D} {j = suc j} (there j∈) i∈ = ⋃⁺ {J = J} j∈ i∈

⋃⁻ : ∀ {J : Subset k} {D : Fin k → Subset n} {i} → i ∈ ⋃[ J ] D → ∃ λ j → j ∈ J × i ∈ D j
⋃⁻ {k = zero} i∈ = Data.Empty.⊥-elim (∉⊥ i∈)
  where import Data.Empty
⋃⁻ {k = suc k} {J = inside ∷ J} {D = D} i∈ with x∈p∪q⁻ (D zero) (⋃[ J ] (λ j → D (suc j))) i∈
... | inj₁ i∈D = zero , here , i∈D
... | inj₂ i∈U = let j , j∈ , i∈Dj = ⋃⁻ {J = J} i∈U in suc j , there j∈ , i∈Dj
⋃⁻ {k = suc k} {J = outside ∷ J} {D = D} i∈ = let j , j∈ , i∈Dj = ⋃⁻ {J = J} i∈ in suc j , there j∈ , i∈Dj

⋃-mono : ∀ {J J′ : Subset k} {D D′ : Fin k → Subset n} → J ⊆ J′ → (∀ j → D j ⊆ D′ j) → ⋃[ J ] D ⊆ ⋃[ J′ ] D′
⋃-mono {J = J} {J′} {D} {D′} J⊆ D⊆ i∈ = let j , j∈ , i∈Dj = ⋃⁻ {J = J} i∈ in ⋃⁺ {J = J′} (J⊆ j∈) (D⊆ j i∈Dj)

------------------------------------------------------------------------
-- Composition and conditionals.

compose : ∀ {A C B : Set} {J : Subset k} {D : Fin k → Subset n}
  (f : (Fin k → C) → B) (g : Fin k → (Fin n → A) → C) →
  Depends J f → (∀ j → Depends (D j) (g j)) → Depends (⋃[ J ] D) (λ x → f (λ j → g j x))
compose {J = J} f g df dg x y a = df _ _ λ j j∈J → dg j x y (λ i i∈Dj → a i (⋃⁺ {J = J} j∈J i∈Dj))

conditional : ∀ {A B : Set} {Dc Df Dg : Subset n} (c : (Fin n → A) → Bool) (f g : (Fin n → A) → B) →
  Depends Dc c → Depends Df f → Depends Dg g →
  Depends (Dc ∪ (Df ∪ Dg)) (λ x → if c x then f x else g x)
conditional {Dc = Dc} {Df} {Dg} c f g dc df dg x y a
  with c x | c y | dc x y (λ i i∈ → a i (x∈p∪q⁺ (inj₁ i∈)))
... | true | .true | refl = df x y λ i i∈ → a i (x∈p∪q⁺ {p = Dc} (inj₂ (x∈p∪q⁺ (inj₁ i∈))))
... | false | .false | refl = dg x y λ i i∈ → a i (x∈p∪q⁺ {p = Dc} (inj₂ (x∈p∪q⁺ {p = Df} (inj₂ i∈))))

------------------------------------------------------------------------
-- Dependency matrices.

Matrix : ℕ → ℕ → Set
Matrix l n = Fin l → Subset n

-- Boolean matrix product: output t of the composite depends on the
-- inputs of the intermediate outputs it depends on.
infixr 9 _⊙_
_⊙_ : Matrix l k → Matrix k n → Matrix l n
(M ⊙ N) t = ⋃[ M t ] N

identity : Matrix n n
identity j = ⁅ j ⁆

compose-matrix : ∀ {A C B : Set} (M : Matrix l k) (N : Matrix k n)
  (f : Fin l → (Fin k → C) → B) (g : Fin k → (Fin n → A) → C) →
  (∀ t → Depends (M t) (f t)) → (∀ j → Depends (N j) (g j)) →
  ∀ t → Depends ((M ⊙ N) t) (λ x → f t (λ j → g j x))
compose-matrix M N f g df dg t = compose (f t) g (df t) dg

private
  ext : ∀ {P Q : Subset n} → P ⊆ Q → Q ⊆ P → P ≡ Q
  ext = ⊆-antisym

⊙-identityˡ : ∀ (N : Matrix k n) j → (identity ⊙ N) j ≡ N j
⊙-identityˡ N j = ext
  (λ i∈ → let j′ , j′∈ , i∈N = ⋃⁻ {J = ⁅ j ⁆} i∈ in subst (λ m → _ ∈ N m) (x∈⁅y⁆⇒x≡y j j′∈) i∈N)
  (λ i∈ → ⋃⁺ {J = ⁅ j ⁆} (x∈⁅x⁆ j) i∈)

⊙-identityʳ : ∀ (M : Matrix l n) t → (M ⊙ identity) t ≡ M t
⊙-identityʳ M t = ext
  (λ i∈ → let j , j∈ , i∈j = ⋃⁻ {J = M t} i∈ in subst (_∈ M t) (sym (x∈⁅y⁆⇒x≡y j i∈j)) j∈)
  (λ i∈ → ⋃⁺ {J = M t} {D = identity} i∈ (x∈⁅x⁆ _))

⊙-assoc : ∀ {m} (M : Matrix l k) (N : Matrix k m) (P : Matrix m n) t → ((M ⊙ N) ⊙ P) t ≡ (M ⊙ (N ⊙ P)) t
⊙-assoc M N P t = ext
  (λ i∈ → let a , a∈ , i∈Pa = ⋃⁻ {J = (M ⊙ N) t} i∈
              j , j∈ , a∈Nj = ⋃⁻ {J = M t} a∈
          in ⋃⁺ {J = M t} j∈ (⋃⁺ {J = N j} a∈Nj i∈Pa))
  (λ i∈ → let j , j∈ , i∈NPj = ⋃⁻ {J = M t} i∈
              a , a∈ , i∈Pa = ⋃⁻ {J = N j} i∈NPj
          in ⋃⁺ {J = (M ⊙ N) t} (⋃⁺ {J = M t} j∈ a∈) i∈Pa)

------------------------------------------------------------------------
-- Composition of dependency matrices (relations) is monotone and
-- distributes over unions.

⊙-mono : ∀ {M M′ : Matrix l k} {N N′ : Matrix k n} → (∀ t → M t ⊆ M′ t) → (∀ j → N j ⊆ N′ j) →
  ∀ t → (M ⊙ N) t ⊆ (M′ ⊙ N′) t
⊙-mono {M = M} {M′} {N} {N′} hM hN t = ⋃-mono {J = M t} {J′ = M′ t} {D = N} {D′ = N′} (hM t) hN

⊙-distribʳ-∪ : ∀ (M M′ : Matrix l k) (N : Matrix k n) t → ((λ s → M s ∪ M′ s) ⊙ N) t ≡ ((M ⊙ N) t ∪ (M′ ⊙ N) t)
⊙-distribʳ-∪ M M′ N t = ext
  (λ i∈ → let j , j∈ , i∈Nj = ⋃⁻ {J = M t ∪ M′ t} i∈ in case (x∈p∪q⁻ (M t) (M′ t) j∈) j i∈Nj)
  (λ i∈ → [ (λ i∈M → let j , j∈ , i∈Nj = ⋃⁻ {J = M t} i∈M in ⋃⁺ {J = M t ∪ M′ t} (x∈p∪q⁺ (inj₁ j∈)) i∈Nj)
          , (λ i∈M′ → let j , j∈ , i∈Nj = ⋃⁻ {J = M′ t} i∈M′ in ⋃⁺ {J = M t ∪ M′ t} (x∈p∪q⁺ {p = M t} (inj₂ j∈)) i∈Nj) ]′
          (x∈p∪q⁻ ((M ⊙ N) t) ((M′ ⊙ N) t) i∈))
  where
  open import Data.Sum.Base using ([_,_]′)
  case : ∀ {i j} → j ∈ M t ⊎ j ∈ M′ t → ∀ jj → i ∈ N j → i ∈ (M ⊙ N) t ∪ (M′ ⊙ N) t
  case (inj₁ j∈) _ i∈ = x∈p∪q⁺ (inj₁ (⋃⁺ {J = M t} j∈ i∈))
  case {i} {j} (inj₂ j∈) _ i∈ = x∈p∪q⁺ {p = (M ⊙ N) t} (inj₂ (⋃⁺ {J = M′ t} j∈ i∈))

⊙-distribˡ-∪ : ∀ (M : Matrix l k) (N N′ : Matrix k n) t → (M ⊙ (λ j → N j ∪ N′ j)) t ≡ ((M ⊙ N) t ∪ (M ⊙ N′) t)
⊙-distribˡ-∪ M N N′ t = ext
  (λ i∈ → let j , j∈ , i∈NN = ⋃⁻ {J = M t} i∈ in
     [ (λ i∈N → x∈p∪q⁺ (inj₁ (⋃⁺ {J = M t} {D = N} j∈ i∈N))) , (λ i∈N′ → x∈p∪q⁺ {p = (M ⊙ N) t} (inj₂ (⋃⁺ {J = M t} {D = N′} j∈ i∈N′))) ]′
     (x∈p∪q⁻ (N j) (N′ j) i∈NN))
  (λ i∈ → [ (λ i∈M → let j , j∈ , i∈Nj = ⋃⁻ {J = M t} i∈M in ⋃⁺ {J = M t} {D = λ j → N j ∪ N′ j} j∈ (x∈p∪q⁺ (inj₁ i∈Nj)))
          , (λ i∈M → let j , j∈ , i∈Nj = ⋃⁻ {J = M t} i∈M in ⋃⁺ {J = M t} {D = λ j → N j ∪ N′ j} j∈ (x∈p∪q⁺ {p = N j} (inj₂ i∈Nj))) ]′
          (x∈p∪q⁻ ((M ⊙ N) t) ((M ⊙ N′) t) i∈))
  where open import Data.Sum.Base using ([_,_]′)

------------------------------------------------------------------------
-- Aggregation: pairs and folds.

open import Data.Product.Base using (_×_) renaming (_,_ to ⟨_,_⟩)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Product.Base

-- Pairing two values depends on the union of their dependencies.
pair : ∀ {A B C : Set} {D E : Subset n} (f : (Fin n → A) → B) (g : (Fin n → A) → C) →
  Depends D f → Depends E g → Depends (D ∪ E) (λ x → ⟨ f x , g x ⟩)
pair {D = D} f g df dg x y a = P.cong₂ ⟨_,_⟩ (df x y (λ i i∈ → a i (x∈p∪q⁺ (inj₁ i∈)))) (dg x y (λ i i∈ → a i (x∈p∪q⁺ {p = D} (inj₂ i∈))))
  where import Relation.Binary.PropositionalEquality as P

-- Folding a list of values with any operation depends on the union of
-- their dependencies (and the seed's).
fold : ∀ {A B : Set} (_⊕_ : B → B → B) {E : Subset n} (z : (Fin n → A) → B) → Depends E z →
  (fs : List (Subset n × ((Fin n → A) → B))) → All (λ p → Depends (Data.Product.Base.proj₁ p) (Data.Product.Base.proj₂ p)) fs →
  Depends (foldr (λ p U → Data.Product.Base.proj₁ p ∪ U) E fs) (λ x → foldr (λ p b → Data.Product.Base.proj₂ p x ⊕ b) (z x) fs)
fold _⊕_ z dz [] [] = dz
fold _⊕_ {E} z dz (⟨ D , f ⟩ ∷ fs) (df ∷ dfs) x y a =
  P.cong₂ _⊕_ (df x y (λ i i∈ → a i (x∈p∪q⁺ (inj₁ i∈))))
              (fold _⊕_ z dz fs dfs x y (λ i i∈ → a i (x∈p∪q⁺ {p = D} (inj₂ i∈))))
  where import Relation.Binary.PropositionalEquality as P
