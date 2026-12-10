{-# OPTIONS --safe --without-K #-}
-- Zeta and Möbius transforms on the Boolean lattice of subsets.
--
-- For f on subsets of {1..k} (bit vectors), the zeta transform is
-- ζf(S) = Σ_{T⊆S} f(T) and the Möbius transform is
-- μf(S) = Σ_{T⊆S} (−1)^|S∖T| f(T). Both are computed one coordinate at a
-- time (`zeta`, `moebius`): a coordinate in S adds (ζ) or subtracts (μ)
-- the value with that coordinate removed, which uses k·2ᵏ additions in
-- place of 3ᵏ. Results:
--   * `zeta-spec`: the fast ζ equals the subset sum Σ_T [T ⊆ S] f(T);
--   * `moebius-zeta`, `zeta-moebius`: μ and ζ are inverse (Möbius
--     inversion on the Boolean lattice, μ(T, S) = (−1)^|S∖T|).
-- Reference: G.-C. Rota, On the foundations of combinatorial theory I,
--   Z. Wahrscheinlichkeitstheorie 2 (1964) 340–368, Section 5 (Möbius
--   function of the Boolean algebra). The coordinatewise transform is
--   Yates' algorithm.
open import Algebra.Bundles using (CommutativeRing)
module Sieve.SubsetMoebius {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Bits.Walsh R using (Bits; Σ; Σ-cong; Σ-+)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:-_; :-_)

zeta moebius : ∀ {k} → (Bits k → Carrier) → Bits k → Carrier
zeta {zero} f [] = f []
zeta {suc k} f (false ∷ S) = zeta (λ T → f (false ∷ T)) S
zeta {suc k} f (true ∷ S) = zeta (λ T → f (false ∷ T)) S + zeta (λ T → f (true ∷ T)) S
moebius {zero} f [] = f []
moebius {suc k} f (false ∷ S) = moebius (λ T → f (false ∷ T)) S
moebius {suc k} f (true ∷ S) = moebius (λ T → f (true ∷ T)) S - moebius (λ T → f (false ∷ T)) S

-- [T ⊆ S].
subset : ∀ {k} → Bits k → Bits k → Carrier
subset [] [] = 1#
subset (true ∷ T) (false ∷ S) = 0#
subset (_ ∷ T) (_ ∷ S) = subset T S

private
  Σ-zero : ∀ k → Σ {k} (λ _ → 0#) ≈ 0#
  Σ-zero zero = refl
  Σ-zero (suc k) = trans (+-cong (Σ-zero k) (Σ-zero k)) (+-identityˡ 0#)

zeta-spec : ∀ {k} (f : Bits k → Carrier) S → zeta f S ≈ Σ (λ T → subset T S * f T)
zeta-spec {zero} f [] = sym (*-identityˡ _)
zeta-spec {suc k} f (false ∷ S) = trans (zeta-spec (λ T → f (false ∷ T)) S)
  (sym (trans (+-congˡ (trans (Σ-cong {k} (λ T → zeroˡ _)) (Σ-zero k))) (+-identityʳ _)))
zeta-spec {suc k} f (true ∷ S) = +-cong (zeta-spec (λ T → f (false ∷ T)) S) (zeta-spec (λ T → f (true ∷ T)) S)

private
  moebius-+ : ∀ {k} (f g : Bits k → Carrier) S → moebius (λ T → f T + g T) S ≈ moebius f S + moebius g S
  moebius-+ {zero} f g [] = refl
  moebius-+ {suc k} f g (false ∷ S) = moebius-+ (λ T → f (false ∷ T)) (λ T → g (false ∷ T)) S
  moebius-+ {suc k} f g (true ∷ S) = trans (+-cong (moebius-+ (λ T → f (true ∷ T)) (λ T → g (true ∷ T)) S)
    (-‿cong (moebius-+ (λ T → f (false ∷ T)) (λ T → g (false ∷ T)) S)))
    (solve 4 (λ a b c d → (a :+ b) :- (c :+ d) := (a :- c) :+ (b :- d)) refl _ _ _ _)

  zeta-+ : ∀ {k} (f g : Bits k → Carrier) S → zeta (λ T → f T + g T) S ≈ zeta f S + zeta g S
  zeta-+ {zero} f g [] = refl
  zeta-+ {suc k} f g (false ∷ S) = zeta-+ (λ T → f (false ∷ T)) (λ T → g (false ∷ T)) S
  zeta-+ {suc k} f g (true ∷ S) = trans (+-cong (zeta-+ (λ T → f (false ∷ T)) (λ T → g (false ∷ T)) S)
    (zeta-+ (λ T → f (true ∷ T)) (λ T → g (true ∷ T)) S))
    (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl _ _ _ _)

  zeta-neg : ∀ {k} (f : Bits k → Carrier) S → zeta (λ T → - f T) S ≈ - zeta f S
  zeta-neg {zero} f [] = refl
  zeta-neg {suc k} f (false ∷ S) = zeta-neg (λ T → f (false ∷ T)) S
  zeta-neg {suc k} f (true ∷ S) = trans (+-cong (zeta-neg (λ T → f (false ∷ T)) S) (zeta-neg (λ T → f (true ∷ T)) S))
    (solve 2 (λ a b → (:- a) :+ (:- b) := :- (a :+ b)) refl _ _)

moebius-zeta : ∀ {k} (f : Bits k → Carrier) S → moebius (zeta f) S ≈ f S
moebius-zeta {zero} f [] = refl
moebius-zeta {suc k} f (false ∷ S) = moebius-zeta (λ T → f (false ∷ T)) S
moebius-zeta {suc k} f (true ∷ S) = trans (+-congʳ (moebius-+ (zeta (λ T → f (false ∷ T))) (zeta (λ T → f (true ∷ T))) S))
  (trans (+-cong (+-cong (moebius-zeta (λ T → f (false ∷ T)) S) (moebius-zeta (λ T → f (true ∷ T)) S)) (-‿cong (moebius-zeta (λ T → f (false ∷ T)) S)))
    (solve 2 (λ a b → (a :+ b) :- a := b) refl _ _))

zeta-moebius : ∀ {k} (f : Bits k → Carrier) S → zeta (moebius f) S ≈ f S
zeta-moebius {zero} f [] = refl
zeta-moebius {suc k} f (false ∷ S) = zeta-moebius (λ T → f (false ∷ T)) S
zeta-moebius {suc k} f (true ∷ S) = trans (+-congˡ (trans (zeta-+ (moebius (λ T → f (true ∷ T))) (λ T → - moebius (λ T → f (false ∷ T)) T) S)
  (+-congˡ (zeta-neg (moebius (λ T → f (false ∷ T))) S))))
  (trans (+-cong (zeta-moebius (λ T → f (false ∷ T)) S) (+-cong (zeta-moebius (λ T → f (true ∷ T)) S) (-‿cong (zeta-moebius (λ T → f (false ∷ T)) S))))
    (solve 2 (λ a b → a :+ (b :- a) := b) refl _ _))
