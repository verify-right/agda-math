{-# OPTIONS --safe --without-K #-}
-- Alternating and symmetric functions of words.
--
-- A function G of words x₁…x_d over a type X, with values in a commutative
-- ring, is alternating (`Alternating`) if exchanging two adjacent letters
-- negates it and two equal adjacent letters give 0; it is symmetric
-- (`Symmetric`) if exchanging adjacent letters leaves it unchanged. Both
-- are stated for the first two letters and then for every word with a
-- fixed first letter, which covers all adjacent positions. Results:
--   * `adjacent-zero`: an alternating G vanishes on every word with two
--     equal adjacent letters (`Adjacent`);
--   * closure: alternating functions are closed under pointwise ≈
--     (`alt-cong`), +, scaling, finite
--     sums (`alt-+`, `alt-scale`, `alt-sum`), products with symmetric
--     functions (`sym-alt`), and precomposition with a letter map
--     (`alt-map`).
-- Vanishing on equal adjacent letters, not only antisymmetry, is required:
-- in characteristic 2 antisymmetry says nothing.
-- Reference: S. Lang, Algebra, revised 3rd ed., Springer GTM 211, 2002,
--   Chapter XIII, §4 (alternating multilinear maps and determinants);
--   Mathlib `AlternatingMap` (map_eq_zero_of_eq, map_swap).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.Alternating {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (Level; _⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)

private
  variable
    a b : Level
    X Y : Set a

-- Conditions on the first two letters.
module _ {X : Set a} where
  Head-alt Head-sym : ∀ {d} → (Vec X d → Carrier) → Set (a ⊔ ℓ)
  Head-alt {zero} G = ⊤
  Head-alt {suc zero} G = ⊤
  Head-alt {suc (suc d)} G = (∀ x y v → G (x ∷ y ∷ v) ≈ - G (y ∷ x ∷ v)) × (∀ x v → G (x ∷ x ∷ v) ≈ 0#)
  Head-sym {zero} G = ⊤
  Head-sym {suc zero} G = ⊤
  Head-sym {suc (suc d)} G = ∀ x y v → G (x ∷ y ∷ v) ≈ G (y ∷ x ∷ v)

  Alternating Symmetric : ∀ {d} → (Vec X d → Carrier) → Set (a ⊔ ℓ)
  Alternating {zero} G = ⊤
  Alternating {suc d} G = Head-alt G × (∀ x → Alternating (λ v → G (x ∷ v)))
  Symmetric {zero} G = ⊤
  Symmetric {suc d} G = Head-sym G × (∀ x → Symmetric (λ v → G (x ∷ v)))

  -- Two equal adjacent letters.
  data Adjacent : ∀ {d} → Vec X d → Set a where
    here : ∀ {d} x (v : Vec X d) → Adjacent (x ∷ x ∷ v)
    there : ∀ {d} x {v : Vec X d} → Adjacent v → Adjacent (x ∷ v)

  adjacent-zero : ∀ {d} {G : Vec X d → Carrier} → Alternating G → ∀ {v} → Adjacent v → G v ≈ 0#
  adjacent-zero ((_ , z) , _) (here x v) = z x v
  adjacent-zero (_ , rest) (there x adj) = adjacent-zero (rest x) adj

  ----------------------------------------------------------------------
  -- Closure

  private
    neg-+ : ∀ p q → - p + - q ≈ - (p + q)
    neg-+ = solve 2 (λ p q → :- p :+ :- q := :- (p :+ q)) refl
    neg-* : ∀ k p → k * - p ≈ - (k * p)
    neg-* = solve 2 (λ k p → k :* (:- p) := :- (k :* p)) refl
    zero-+ : ∀ {p q} → p ≈ 0# → q ≈ 0# → p + q ≈ 0#
    zero-+ hp hq = trans (+-cong hp hq) (+-identityˡ 0#)

  alt-cong : ∀ {d} {G H : Vec X d → Carrier} → (∀ v → G v ≈ H v) → Alternating G → Alternating H
  alt-cong {zero} e _ = tt
  alt-cong {suc zero} e _ = tt , λ _ → tt
  alt-cong {suc (suc d)} e ((gs , gz) , g) =
    ((λ x y v → trans (sym (e _)) (trans (gs x y v) (-‿cong (e _)))) , (λ x v → trans (sym (e _)) (gz x v)))
    , λ x → alt-cong (λ v → e (x ∷ v)) (g x)

  alt-+ : ∀ {d} {G H : Vec X d → Carrier} → Alternating G → Alternating H → Alternating (λ v → G v + H v)
  alt-+ {zero} _ _ = tt
  alt-+ {suc zero} (_ , g) (_ , h) = tt , λ _ → tt
  alt-+ {suc (suc d)} ((gs , gz) , g) ((hs , hz) , h) =
    ((λ x y v → trans (+-cong (gs x y v) (hs x y v)) (neg-+ _ _)) , (λ x v → zero-+ (gz x v) (hz x v)))
    , λ x → alt-+ (g x) (h x)

  alt-scale : ∀ {d} k {G : Vec X d → Carrier} → Alternating G → Alternating (λ v → k * G v)
  alt-scale {zero} k _ = tt
  alt-scale {suc zero} k (_ , g) = tt , λ _ → tt
  alt-scale {suc (suc d)} k ((gs , gz) , g) =
    ((λ x y v → trans (*-congˡ (gs x y v)) (neg-* k _)) , (λ x v → trans (*-congˡ (gz x v)) (zeroʳ k)))
    , λ x → alt-scale k (g x)

  alt-zero : ∀ {d} → Alternating {d} (λ _ → 0#)
  alt-zero {zero} = tt
  alt-zero {suc zero} = tt , λ _ → tt
  alt-zero {suc (suc d)} = ((λ _ _ _ → sym -0≈0) , (λ _ _ → refl)) , λ _ → alt-zero
    where -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

  alt-sum : ∀ {d n} (G : Fin n → Vec X d → Carrier) → (∀ i → Alternating (G i)) → Alternating (λ v → sum (λ i → G i v))
  alt-sum {n = zero} G h = alt-zero
  alt-sum {n = suc n} G h = alt-+ (h Data.Fin.Base.zero) (alt-sum (λ i → G (Data.Fin.Base.suc i)) (λ i → h (Data.Fin.Base.suc i)))

  sym-alt : ∀ {d} {S G : Vec X d → Carrier} → Symmetric S → Alternating G → Alternating (λ v → S v * G v)
  sym-alt {zero} _ _ = tt
  sym-alt {suc zero} (_ , s) (_ , g) = tt , λ _ → tt
  sym-alt {suc (suc d)} (ss , s) ((gs , gz) , g) =
    ((λ x y v → trans (*-cong (ss x y v) (gs x y v)) (neg-* _ _)) , (λ x v → trans (*-congˡ (gz x v)) (zeroʳ _)))
    , λ x → sym-alt (s x) (g x)

  sym-scale : ∀ {d} k {S : Vec X d → Carrier} → Symmetric S → Symmetric (λ v → k * S v)
  sym-scale {zero} k _ = tt
  sym-scale {suc zero} k (_ , s) = tt , λ _ → tt
  sym-scale {suc (suc d)} k (ss , s) = (λ x y v → *-congˡ (ss x y v)) , λ x → sym-scale k (s x)

alt-map : ∀ {X : Set a} {Y : Set b} (f : X → Y) {d} {G : Vec Y d → Carrier} → Alternating G → Alternating (λ v → G (map f v))
alt-map f {zero} _ = tt
alt-map f {suc zero} (_ , g) = tt , λ _ → tt
alt-map f {suc (suc d)} ((gs , gz) , g) = ((λ x y v → gs (f x) (f y) (map f v)) , (λ x v → gz (f x) (map f v))) , λ x → alt-map f (g (f x))
