{-# OPTIONS --safe --without-K #-}
-- Gao decoding from evaluation nodes and a received word.
--
-- `Codes.GaoDecoding` takes the interpolant a of the received word y as a
-- parameter. Here a is Newton's interpolant (`Polynomial.Newton`) on the
-- nodes x₁, …, x_n. Newton interpolation needs an inverse of xⱼ − xᵢ for
-- i < j; in a field, these exist exactly when the nodes are distinct.
-- The results of `Codes.GaoDecoding` therefore hold for any distinct nodes
-- and any received word, with no further assumption:
--
-- * `interpolant-eval`: the interpolant agrees with y at every node;
-- * `decode`: the decoder `Gao.gao` applied to the interpolant;
-- * `decode-complete`: if deg f < k₀, the distance of f from y is ≤ e and
--   n ≥ k₀ + 2e, then `decode` returns f;
-- * `decode-sound`: a returned word has degree < k₀ and distance ≤ e;
-- * `decode-agrees`: a returned word is the unique codeword within e.
-- Reference: S. Gao, A new algorithm for decoding Reed–Solomon codes,
--   Communications, Information and Network Security, Kluwer, 2003, 55–68.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃; Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
module Codes.GaoInterpolation {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
import Ring.IntegerSolver polyRing as P
open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse 1≢0
  using (Below; reconstruct)
import Codes.GaoDecoding {A} {_⊕_} {_⊗_} {⊖_} {𝟘} {𝟙} isField _≟_ inverse 1≢0 as G
open import Algebra.Bundles using (CommutativeRing)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; _∷_; [])
open import Data.Vec.Base as V using (Vec; fromList; toList; lookup)
open import Data.Vec.Properties using (toList∘fromList)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Maybe.Base using (Maybe; just)
open import Polynomial.Newton Ring as N using (Units; interpolate; at-nodes)
import Polynomial.Vector (CommutativeRing.semiring Ring) as PV
open import Data.Empty using (⊥-elim)

private
  diff-zero : ∀ a b → (a ⊕ (⊖ b)) ≡ 𝟘 → a ≡ b
  diff-zero a b h = trans (solve 2 (λ a b → a := (a :+ :- b) :+ b) refl a b)
    (trans (cong (_⊕ b) h) (solve 1 (λ b → con (+ 0) :+ b := b) refl b))

  ∈-lookup : ∀ {n} (xs : Vec A n) {x} → x ∈ toList xs → ∃ λ i → lookup xs i ≡ x
  ∈-lookup (x V.∷ xs) (here refl) = zero , refl
  ∈-lookup (x V.∷ xs) (there h) with ∈-lookup xs h
  ... | i , eq = suc i , eq

  all-lookup : ∀ {n r} (xs : Vec A n) → All (r ≢_) (toList xs) → ∀ i → r ≢ lookup xs i
  all-lookup (x V.∷ xs) (p ∷ ps) zero = p
  all-lookup (x V.∷ xs) (p ∷ ps) (suc i) = all-lookup xs ps i

  units : ∀ {n} (xs : Vec A n) → AllPairs _≢_ (toList xs) → Units xs
  units V.[] [] = _
  units (r V.∷ xs) (ne ∷ d) = (λ i → let j = lookup xs i
                                         ne' : (j ⊕ (⊖ r)) ≢ 𝟘
                                         ne' h = all-lookup xs ne i (sym (diff-zero j r h))
                                     in inverse (j ⊕ (⊖ r)) ne') , units xs d

  eval-vec : ∀ {n} (v : Vec A n) x → PV.eval v x ≡ eval (toList v) x
  eval-vec V.[] x = refl
  eval-vec (a V.∷ v) x = cong (λ u → a ⊕ (x ⊗ u)) (eval-vec v x)

-- Newton's interpolant of y on distinct nodes.
interpolant : (xs : List A) → AllPairs _≢_ xs → (A → A) → Poly
interpolant xs d y = toList (interpolate (fromList xs) (units (fromList xs) (subst (AllPairs _≢_) (sym (toList∘fromList xs)) d))
                               (λ i → y (lookup (fromList xs) i)))

interpolant-at : ∀ {xs} (d : AllPairs _≢_ xs) y i →
  eval (interpolant xs d y) (lookup (fromList xs) i) ≡ y (lookup (fromList xs) i)
interpolant-at {xs} d y i = trans (sym (eval-vec v (lookup (fromList xs) i)))
  (at-nodes (fromList xs) u (λ j → y (lookup (fromList xs) j)) i)
  where
  u = units (fromList xs) (subst (AllPairs _≢_) (sym (toList∘fromList xs)) d)
  v = interpolate (fromList xs) u (λ j → y (lookup (fromList xs) j))

interpolant-eval : ∀ {xs} (d : AllPairs _≢_ xs) y {x} → x ∈ xs → eval (interpolant xs d y) x ≡ y x
interpolant-eval {xs} d y h = go (∈-lookup (fromList xs) (subst (_ ∈_) (sym (toList∘fromList xs)) h))
  where
  go : ∀ {x} → (∃ λ i → lookup (fromList xs) i ≡ x) → eval (interpolant xs d y) x ≡ y x
  go (i , refl) = interpolant-at d y i

-- The decoder, from nodes and received word.
module Decode (y : A → A) (xs : List A) (d : AllPairs _≢_ xs) (k₀ e : ℕ) (le : k₀ ℕ.+ e ℕ.+ e ≤ length xs) where
  private
    a = interpolant xs d y
    module Run = G.GaoRun y xs a k₀ e le

  decode : Maybe Poly
  decode = Run.gao

  decode-sound : ∀ {z} → decode ≡ just z → Below z k₀ × G.Word.distance y z xs ≤ e
  decode-sound = Run.gao-sound

  decode-complete : ∀ {f} → Below f k₀ → G.Word.distance y f xs ≤ e →
    Σ Poly λ q → decode ≡ just q × q ≈ₚ f
  decode-complete = Run.gao-complete d (interpolant-eval d y)

  decode-agrees : ∀ {z f} → decode ≡ just z → Below f k₀ → G.Word.distance y f xs ≤ e → z ≈ₚ f
  decode-agrees = G.gao-agrees {y} {xs} {a} {k₀} {e} {le}
    {reconstruct (G.vanishing xs) a (length xs) (k₀ ℕ.+ e) (G.vanishing-degree xs) (ℕP.≤-trans (ℕP.m≤m+n (k₀ ℕ.+ e) e) le)} d
