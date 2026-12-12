{-# OPTIONS --safe --without-K #-}
-- The span of r independent vectors in 𝔽_q^d has q^r elements.
--
-- F is a field on Fin q. For an independent family v₁, …, v_r
-- (`LinearAlgebra.BasisExtension.Independent`) the map c ↦ Σ cᵢvᵢ is
-- injective on coefficient tables: Σ cᵢvᵢ = Σ c′ᵢvᵢ gives Σ (cᵢ − c′ᵢ)vᵢ = 0
-- (`combo-sub`), so c = c′. Its image is exactly the span, so by
-- `Counting.InjectiveImage.image-count` and the table counting of
-- `Counting.FunctionCount`,
--   #{x ∈ 𝔽_q^d : x ∈ span(v)} = q^r                              (`span-count`),
-- and every translate a + span(v) has q^r points (`affine-count`).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Ch. I §5; R. Lidl,
-- H. Niederreiter, Finite Fields (1997), §1 (|V| = q^dim V).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SpanCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_^_)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (¬?)
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; _≐_)
open import LinearAlgebra.BasisExtension isField _≟_ inverse nontrivial using (combo; InSpan; Independent; in-span?)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#; +-congʳ; -‿inverseʳ; +-identityˡ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋; ∑-distrib-+)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)
open import Counting.Finite using (Finite; size; to; from; strictlyInverseˡ; strictlyInverseʳ; vectors; count; indicator; does-⇔)
open import Counting.FunctionCount using (countF; vectors-size)
open import Counting.InjectiveImage using (image; image-count)
open import Counting.FreeOrbits using ([_])
import Algebra.Properties.Ring as RingP
import Data.Nat.Properties as NP
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum-cong-≋ to ℕsum-cong; sum to ℕsum)

-- #{¬P} + #{P} = m over Fin m.
complement : ∀ {m} {p} {P : Fin m → Set p} (P? : ∀ i → Dec (P i)) →
  ℕsum (λ i → indicator (does (¬? (P? i)))) ℕ.+ ℕsum (λ i → indicator (does (P? i))) ≡ m
complement {ℕ.zero} P? = refl
complement {ℕ.suc m} P? with P? Fin.zero
... | yes _ = trans (NP.+-suc _ _) (cong ℕ.suc (complement (λ i → P? (Fin.suc i))))
... | no _ = cong ℕ.suc (complement (λ i → P? (Fin.suc i)))

in-span-dec : ∀ {r d} (v : Fin r → Row d) x → Dec (InSpan v x)
in-span-dec v x with in-span? v x
... | inj₁ s = yes s
... | inj₂ n = no n

private
  combo-cong : ∀ {r d} {c c′ : Row r} (v : Fin r → Row d) → c ≐ c′ → combo c v ≐ combo c′ v
  combo-cong v e j = sum-cong-≋ (λ i → cong (_* v i j) (e i))

  -- Σ (cᵢ − c′ᵢ)vᵢ = Σ cᵢvᵢ − Σ c′ᵢvᵢ.
  neg-sum : ∀ {m} (f : Fin m → Fin q) → sum (λ i → - f i) ≡ - sum f
  neg-sum {ℕ.zero} f = sym (RingP.-0#≈0# (CommutativeRing.ring Field))
  neg-sum {ℕ.suc m} f = trans (cong (- f Fin.zero +_) (neg-sum (λ i → f (Fin.suc i)))) (RingP.-‿+-comm (CommutativeRing.ring Field) (f Fin.zero) _)
    where import Data.Fin.Base as Fin

  combo-sub : ∀ {r d} (c c′ : Row r) (v : Fin r → Row d) j → combo (λ i → c i + - c′ i) v j ≡ combo c v j + - combo c′ v j
  combo-sub c c′ v j = trans (sum-cong-≋ (λ i → solve 3 (λ a b x → (a :+ :- b) :* x := a :* x :+ :- (b :* x)) refl (c i) (c′ i) (v i j)))
    (trans (∑-distrib-+ (λ i → c i * v i j) (λ i → - (c′ i * v i j))) (cong (combo c v j +_) (neg-sum (λ i → c′ i * v i j))))

  -- a + −b = 0 ⇒ a = b.
  cancel : ∀ a b → a + - b ≡ 0# → a ≡ b
  cancel a b e = trans (solve 2 (λ a b → a := (a :+ :- b) :+ b) refl a b) (trans (cong (_+ b) e) (+-identityˡ b))

module _ {r d : ℕ} (v : Fin r → Row d) (indep : Independent v) where

  private
    Vr = vectors q r
    Vd = vectors q d

    -- Coefficient table ↦ table of the combination.
    h : Fin (size Vr) → Fin (size Vd)
    h i = from Vd (tabulate (combo (lookup (to Vr i)) v))

    h-injective : Injective _≡_ _≡_ h
    h-injective {i} {j} e = trans (sym (strictlyInverseʳ Vr i)) (trans (cong (from Vr) tables) (strictlyInverseʳ Vr j))
      where
      ci = lookup (to Vr i)
      cj = lookup (to Vr j)
      same : combo ci v ≐ combo cj v
      same k = trans (sym (lookup∘tabulate (combo ci v) k))
        (trans (cong (λ w → lookup w k) (trans (sym (strictlyInverseˡ Vd _)) (trans (cong (to Vd) e) (strictlyInverseˡ Vd _))))
          (lookup∘tabulate (combo cj v) k))
      coeffs : ci ≐ cj
      coeffs = λ k → cancel (ci k) (cj k) (indep (λ i′ → ci i′ + - cj i′) (λ l → trans (combo-sub ci cj v l) (trans (cong (_+ - combo cj v l) (same l)) (-‿inverseʳ (combo cj v l)))) k)
      tables : to Vr i ≡ to Vr j
      tables = trans (sym (tabulate∘lookup (to Vr i))) (trans (tabulate-cong coeffs) (tabulate∘lookup (to Vr j)))

    -- y lies in the image of h exactly when its table lies in the span.
    image⇔span : ∀ y → does (any? (λ i → h i ≟ y)) ≡ does (in-span-dec v (lookup (to Vd y)))
    image⇔span y = does-⇔ into back (any? (λ i → h i ≟ y)) (in-span-dec v (lookup (to Vd y)))
      where
      into : (∃ λ i → h i ≡ y) → InSpan v (lookup (to Vd y))
      into (i , e) = lookup (to Vr i) , λ k → trans (sym (lookup∘tabulate (combo (lookup (to Vr i)) v) k))
        (cong (λ w → lookup w k) (trans (sym (strictlyInverseˡ Vd _)) (cong (to Vd) e)))
      back : InSpan v (lookup (to Vd y)) → ∃ λ i → h i ≡ y
      back (c , s) = from Vr (tabulate c) , trans (cong (from Vd) (tabulate-cong λ k →
          trans (combo-cong v (λ l → trans (cong (λ w → lookup w l) (strictlyInverseˡ Vr (tabulate c))) (lookup∘tabulate c l)) k) (s k)))
        (trans (cong (from Vd) (tabulate∘lookup (to Vd y))) (strictlyInverseʳ Vd y))

    bool : ∀ b → [ b ] ≡ indicator b
    bool true = refl
    bool false = refl

  span-count : countF (in-span-dec v) ≡ q ^ r
  span-count = trans (ℕsum-cong {size Vd} (λ y → trans (cong indicator (sym (image⇔span y))) (sym (bool _))))
    (trans (image-count h h-injective) (vectors-size q r))

  -- Outside the span: #{x : x ∉ span(v)} + q^r = q^d (`outside-count`):
  -- the number of vectors that extend v to an independent family of r + 1
  -- (`LinearAlgebra.BasisExtension.extend`) is q^d − q^r.
  outside-count : countF (λ x → ¬? (in-span-dec v x)) ℕ.+ q ^ r ≡ q ^ d
  outside-count = trans (cong (countF (λ x → ¬? (in-span-dec v x)) ℕ.+_) (sym span-count))
    (trans (complement {size (vectors q d)} (λ i → in-span-dec v (lookup (to (vectors q d) i)))) (vectors-size q d))

-- Converse of `LinearAlgebra.BasisExtension.extend`: if (e, v) is
-- independent then v is independent and e ∉ span(v)  (`restrict`, `outside`).
module _ {r d : ℕ} (e : Row d) (v : Fin r → Row d) where
  open import Data.Vec.Functional using () renaming (_∷_ to cons)
  open CommutativeRing Field using (1#; zeroˡ; *-identityˡ; -‿cong)

  restrict : Independent (cons e v) → Independent v
  restrict ind c z i = ind (cons 0# c) (λ j → trans (cong (_+ combo c v j) (zeroˡ (e j))) (trans (+-identityˡ _) (z j))) (Fin.suc i)

  outside : Independent (cons e v) → ¬ InSpan v e
  outside ind (c , s) = nontrivial (trans (sym (RingP.-‿involutive (CommutativeRing.ring Field) 1#))
    (trans (cong -_ minus-one) (RingP.-0#≈0# (CommutativeRing.ring Field))))
    where
    minus-one : - 1# ≡ 0#
    minus-one = ind (cons (- 1#) c) (λ j → trans (cong (_+ combo c v j) (neg-one-mul (e j)))
      (trans (cong (- e j +_) (s j)) (trans (CommutativeRing.+-comm Field (- e j) (e j)) (-‿inverseʳ (e j))))) Fin.zero
      where
      neg-one-mul : ∀ x → - 1# * x ≡ - x
      neg-one-mul x = trans (sym (RingP.-‿distribˡ-* (CommutativeRing.ring Field) 1# x)) (cong -_ (*-identityˡ x))

-- Affine subspaces: #{x : x − a ∈ span(v)} = q^r (`affine-count`), by
-- transporting `span-count` along the translation x ↦ x − a
-- (`Counting.FunctionCount.countF-bijection`).
module _ {r d : ℕ} (v : Fin r → Row d) (indep : Independent v) (a : Row d) where
  open import Counting.FunctionCount using (countF-bijection)

  private
    sub add : Row d → Row d
    sub x j = x j + - a j
    add y j = y j + a j

    in-span-resp : ∀ {y y′ : Row d} → (∀ j → y j ≡ y′ j) → InSpan v y → InSpan v y′
    in-span-resp e (c , s) = c , λ j → trans (s j) (e j)

  affine-count : countF (λ x → in-span-dec v (sub x)) ≡ q ^ r
  affine-count = trans (countF-bijection (λ x → in-span-dec v (sub x)) (in-span-dec v) sub add
      (λ e j → cong (_+ - a j) (e j)) (λ e j → cong (_+ a j) (e j))
      (λ y j → solve 2 (λ y a → (y :+ a) :+ :- a := y) refl (y j) (a j))
      (λ x j → solve 2 (λ x a → (x :+ :- a) :+ a := x) refl (x j) (a j))
      in-span-resp (λ x p → p) (λ x p → p))
    (span-count v indep)
