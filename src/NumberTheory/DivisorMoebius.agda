{-# OPTIONS --safe --without-K #-}
-- Möbius inversion on the divisor lattice, in exponent coordinates.
--
-- A divisor d = Π pᵢ^{iᵢ} of n = Π pᵢ^{eᵢ} is its exponent vector
-- (i₁, …, i_k); d ∣ d′ is the coordinatewise order. For f on exponent
-- vectors (functions on ℕᵏ) define, one coordinate at a time,
--   ζ f (i, S) = Σ_{j ≤ i} ζ f(j, ·) (S)          (`zeta`: prefix sums),
--   μ f (i, S) = μ f(i, ·)(S) − μ f(i − 1, ·)(S)   (`moebius`: differences, i > 0).
-- So ζ f(d) = Σ_{d′ ∣ d} f(d′), and μ is Möbius inversion: μ(ζ f) = f
-- (`moebius-zeta`) and ζ(μ f) = f (`zeta-moebius`). The coefficient of
-- f(d′) in μ f(d) is the number-theoretic μ(d/d′): it vanishes unless every
-- exponent drops by at most one. Restricted to {0, 1}ᵏ this is
-- `Sieve.SubsetMoebius` (squarefree n).
-- Reference: Rota, On the foundations of combinatorial theory I (1964),
-- Section 5 (Möbius functions of products of chains); Hardy–Wright,
-- Theorem 266 (Möbius inversion).
open import Algebra.Bundles using (CommutativeRing)
module NumberTheory.DivisorMoebius {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:-_; :-_)

Exponents : ℕ → Set
Exponents k = Vec ℕ k

zeta moebius : ∀ {k} → (Exponents k → Carrier) → Exponents k → Carrier
zeta {zero} f [] = f []
zeta {suc k} f (zero ∷ S) = zeta (λ T → f (zero ∷ T)) S
zeta {suc k} f (suc i ∷ S) = zeta f (i ∷ S) + zeta (λ T → f (suc i ∷ T)) S
moebius {zero} f [] = f []
moebius {suc k} f (zero ∷ S) = moebius (λ T → f (zero ∷ T)) S
moebius {suc k} f (suc i ∷ S) = moebius (λ T → f (suc i ∷ T)) S - moebius (λ T → f (i ∷ T)) S

private
  moebius-+ : ∀ {k} (f g : Exponents k → Carrier) S → moebius (λ T → f T + g T) S ≈ moebius f S + moebius g S
  moebius-+ {zero} f g [] = refl
  moebius-+ {suc k} f g (zero ∷ S) = moebius-+ (λ T → f (zero ∷ T)) (λ T → g (zero ∷ T)) S
  moebius-+ {suc k} f g (suc i ∷ S) = trans (+-cong (moebius-+ (λ T → f (suc i ∷ T)) (λ T → g (suc i ∷ T)) S)
    (-‿cong (moebius-+ (λ T → f (i ∷ T)) (λ T → g (i ∷ T)) S)))
    (solve 4 (λ a b c d → (a :+ b) :- (c :+ d) := (a :- c) :+ (b :- d)) refl _ _ _ _)

  zeta-+ : ∀ {k} (f g : Exponents k → Carrier) S → zeta (λ T → f T + g T) S ≈ zeta f S + zeta g S
  zeta-+ {zero} f g [] = refl
  zeta-+ {suc k} f g (zero ∷ S) = zeta-+ (λ T → f (zero ∷ T)) (λ T → g (zero ∷ T)) S
  zeta-+ {suc k} f g (suc i ∷ S) = trans (+-cong (zeta-+ f g (i ∷ S)) (zeta-+ (λ T → f (suc i ∷ T)) (λ T → g (suc i ∷ T)) S))
    (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl _ _ _ _)

  zeta-neg : ∀ {k} (f : Exponents k → Carrier) S → zeta (λ T → - f T) S ≈ - zeta f S
  zeta-neg {zero} f [] = refl
  zeta-neg {suc k} f (zero ∷ S) = zeta-neg (λ T → f (zero ∷ T)) S
  zeta-neg {suc k} f (suc i ∷ S) = trans (+-cong (zeta-neg f (i ∷ S)) (zeta-neg (λ T → f (suc i ∷ T)) S))
    (solve 2 (λ a b → (:- a) :+ (:- b) := :- (a :+ b)) refl _ _)

  -- ζ along the first coordinate at i, then the rest.
  zeta-row : ∀ {k} (f : Exponents (suc k) → Carrier) i S → zeta f (suc i ∷ S) ≈ zeta f (i ∷ S) + zeta (λ T → f (suc i ∷ T)) S
  zeta-row f i S = refl

moebius-zeta : ∀ {k} (f : Exponents k → Carrier) S → moebius (zeta f) S ≈ f S
moebius-zeta {zero} f [] = refl
moebius-zeta {suc k} f (zero ∷ S) = moebius-zeta (λ T → f (zero ∷ T)) S
moebius-zeta {suc k} f (suc i ∷ S) = begin
  moebius (λ T → zeta f (i ∷ T) + zeta (λ U → f (suc i ∷ U)) T) S - moebius (λ T → zeta f (i ∷ T)) S
    ≈⟨ +-congʳ (moebius-+ (λ T → zeta f (i ∷ T)) (zeta (λ U → f (suc i ∷ U))) S) ⟩
  (moebius (λ T → zeta f (i ∷ T)) S + moebius (zeta (λ U → f (suc i ∷ U))) S) - moebius (λ T → zeta f (i ∷ T)) S
    ≈⟨ +-congʳ (+-congˡ (moebius-zeta (λ U → f (suc i ∷ U)) S)) ⟩
  (moebius (λ T → zeta f (i ∷ T)) S + f (suc i ∷ S)) - moebius (λ T → zeta f (i ∷ T)) S
    ≈⟨ solve 2 (λ a b → (a :+ b) :- a := b) refl _ _ ⟩
  f (suc i ∷ S) ∎
  where open import Relation.Binary.Reasoning.Setoid setoid

zeta-moebius : ∀ {k} (f : Exponents k → Carrier) S → zeta (moebius f) S ≈ f S
zeta-moebius {zero} f [] = refl
zeta-moebius {suc k} f (zero ∷ S) = zeta-moebius (λ T → f (zero ∷ T)) S
zeta-moebius {suc k} f (suc i ∷ S) = begin
  zeta (moebius f) (i ∷ S) + zeta (λ T → moebius (λ U → f (suc i ∷ U)) T - moebius (λ U → f (i ∷ U)) T) S
    ≈⟨ +-cong (zeta-moebius f (i ∷ S)) (trans (zeta-+ (moebius (λ U → f (suc i ∷ U))) (λ T → - moebius (λ U → f (i ∷ U)) T) S)
         (+-cong (zeta-moebius (λ U → f (suc i ∷ U)) S) (trans (zeta-neg (moebius (λ U → f (i ∷ U))) S) (-‿cong (zeta-moebius (λ U → f (i ∷ U)) S))))) ⟩
  f (i ∷ S) + (f (suc i ∷ S) - f (i ∷ S))
    ≈⟨ solve 2 (λ a b → a :+ (b :- a) := b) refl _ _ ⟩
  f (suc i ∷ S) ∎
  where open import Relation.Binary.Reasoning.Setoid setoid

-- Ramanujan sums. Fix primes p₁, …, p_k (as ring elements). A divisor
-- with exponents D has value Π pᵢ^{Dᵢ} (`value`); D ∣ M is coordinatewise ≤.
-- c_N(M) = Σ_{D ∣ N} μ(N/D)·D·[D ∣ M] (`ramanujan`), and
--   Σ_{D ∣ N} c_D(M) = N·[N ∣ M]                         (`ramanujan-sum`),
-- an instance of `zeta-moebius`.
module Ramanujan {k} (p : Vec Carrier k) where
  open import Data.Bool.Base using (Bool; true; false; _∧_)
  open import Data.Nat.Base using (_≤ᵇ_)
  open import Data.Vec.Base using (zipWith; foldr′)

  value : Exponents k → Carrier
  value D = foldr′ _*_ 1# (zipWith pow p D)
    where
    pow : Carrier → ℕ → Carrier
    pow x zero = 1#
    pow x (suc n) = x * pow x n

  divides : ∀ {m} → Exponents m → Exponents m → Bool
  divides [] [] = true
  divides (d ∷ D) (e ∷ E) = (d ≤ᵇ e) ∧ divides D E

  indicator : Bool → Carrier
  indicator true = 1#
  indicator false = 0#

  ramanujan : Exponents k → Exponents k → Carrier
  ramanujan N M = moebius (λ D → indicator (divides D M) * value D) N

  ramanujan-sum : ∀ N M → zeta (λ D → ramanujan D M) N ≈ indicator (divides N M) * value N
  ramanujan-sum N M = zeta-moebius (λ D → indicator (divides D M) * value D) N
