{-# OPTIONS --safe --without-K #-}
-- Derivatives of functions on a commutative ring and planar functions.
--
-- The derivative of f in direction a is Dₐf(x) = f(x + a) - f(x). A
-- function f is planar (perfect nonlinear in one variable) when every
-- Dₐf with a ≠ 0 is a bijection; over a finite field this means every
-- difference f(x + a) - f(x) = y has exactly one solution, the optimal
-- resistance to differential cryptanalysis. Results:
--   * calculus of derivatives: additivity (`D-+`), constants (`D-const`),
--     additive maps have constant derivative ℓ(a) (`D-additive`), hence
--     adding an additive map shifts every derivative by a constant
--     (`D-+-additive`) and an additive map is never planar, and the cocycle rule
--     D_{a+b}f(x) = Dₐf(x) + D_bf(x + a) (`D-cocycle`);
--   * x ↦ x² is planar whenever 2a is a unit: Dₐ(x²) = 2ax + a² has the
--     explicit inverse y ↦ u(y - a²) where u·2a = 1 (`square-inverseˡ`,
--     `square-inverseʳ`);
--   * in characteristic 2 nothing is planar: Dₐf(x + a) = Dₐf(x) while
--     x + a ≠ x for a ≠ 0 (`char-two-collision`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Combinatorics/BooleanFunction/FiniteFieldBent/Basic.lean,
--   `fwdDiff_const_add`, `fwdDiff_add_addMonoidHom`,
--   `fwdDiff_add_increment`, `isPlanar_sq_of_char_ne_two`,
--   `not_isPlanar_of_char_eq_two`, `not_isPlanar_addMonoidHom`
--   (constructive counterpart: commutative rings with an explicit inverse
--   of 2a instead of fields of characteristic ≠ 2; bijectivity as a
--   two-sided inverse).
-- References: K. Nyberg, "Perfect nonlinear S-boxes", EUROCRYPT 1991,
-- LNCS 547, 378–386; P. Dembowski, T. G. Ostrom, "Planes of order n with
-- collineation groups of order n²", Math. Z. 103 (1968), 239–258.
open import Algebra.Bundles using (CommutativeRing)
module Boolean.Planar {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)

Fun : Set c
Fun = Carrier → Carrier

-- f respects the ring's equality.
Congruent : Fun → Set (c ⊔ ℓ)
Congruent f = ∀ {x y} → x ≈ y → f x ≈ f y

D : Carrier → Fun → Fun
D a f x = f (x + a) - f x

------------------------------------------------------------------------
-- Calculus of derivatives

D-+ : ∀ a f g x → D a (λ y → f y + g y) x ≈ D a f x + D a g x
D-+ a f g x = solve 4 (λ p q r s → (p :+ q) :- (r :+ s) := (p :- r) :+ (q :- s)) refl
  (f (x + a)) (g (x + a)) (f x) (g x)

D-const : ∀ a k x → D a (λ _ → k) x ≈ 0#
D-const a k x = -‿inverseʳ k

-- Additive maps have constant derivatives.
Additive : Fun → Set (c ⊔ ℓ)
Additive f = ∀ x y → f (x + y) ≈ f x + f y

D-additive : ∀ {f} → Additive f → ∀ a x → D a f x ≈ f a
D-additive {f} add a x = begin
  f (x + a) - f x      ≈⟨ +-congʳ (add x a) ⟩
  (f x + f a) - f x    ≈⟨ solve 2 (λ p q → (p :+ q) :- p := q) refl (f x) (f a) ⟩
  f a                  ∎

D-+-additive : ∀ {g} → Additive g → ∀ a f x → D a (λ y → f y + g y) x ≈ D a f x + g a
D-+-additive {g} add a f x = trans (D-+ a f g x) (+-congˡ (D-additive add a x))

D-cocycle : ∀ {f} → Congruent f → ∀ a b x → D (a + b) f x ≈ D a f x + D b f (x + a)
D-cocycle {f} cong a b x = begin
  f (x + (a + b)) - f x                         ≈⟨ +-congʳ (cong (sym (+-assoc x a b))) ⟩
  f ((x + a) + b) - f x                         ≈⟨ solve 3 (λ p q r → r :- p := (q :- p) :+ (r :- q)) refl
                                                     (f x) (f (x + a)) (f ((x + a) + b)) ⟩
  (f (x + a) - f x) + (f ((x + a) + b) - f (x + a)) ∎

------------------------------------------------------------------------
-- The square map is planar when 2a is a unit

square : Fun
square x = x * x

D-square : ∀ a x → D a square x ≈ (a + a) * x + a * a
D-square a x = solve 2 (λ a x → (x :+ a) :* (x :+ a) :- x :* x := (a :+ a) :* x :+ a :* a) refl a x

module Square (a u : Carrier) (unit : u * (a + a) ≈ 1#) where

  -- The solution of Dₐ(x²) = y.
  solve-for : Carrier → Carrier
  solve-for y = u * (y - a * a)

  private
    scale : ∀ w → u * ((a + a) * w) ≈ w
    scale w = trans (sym (*-assoc u (a + a) w)) (trans (*-congʳ unit) (*-identityˡ w))

  square-inverseˡ : ∀ x → solve-for (D a square x) ≈ x
  square-inverseˡ x = begin
    u * (D a square x - a * a)              ≈⟨ *-congˡ (+-congʳ (D-square a x)) ⟩
    u * (((a + a) * x + a * a) - a * a)     ≈⟨ *-congˡ (solve 2 (λ t s → (t :+ s) :- s := t) refl ((a + a) * x) (a * a)) ⟩
    u * ((a + a) * x)                       ≈⟨ scale x ⟩
    x                                       ∎

  square-inverseʳ : ∀ y → D a square (solve-for y) ≈ y
  square-inverseʳ y = begin
    D a square (solve-for y)                ≈⟨ D-square a (solve-for y) ⟩
    (a + a) * (u * (y - a * a)) + a * a     ≈⟨ +-congʳ (trans (*-congˡ (*-comm u _)) (trans (sym (*-assoc _ _ u))
                                                 (trans (*-comm _ u) (scale (y - a * a))))) ⟩
    (y - a * a) + a * a                     ≈⟨ solve 2 (λ y s → (y :- s) :+ s := y) refl y (a * a) ⟩
    y                                       ∎

------------------------------------------------------------------------
-- Characteristic 2: no function is planar

-- A nonzero shift moves every point.
shift-moves : ∀ {a} → ¬ (a ≈ 0#) → ∀ x → ¬ (x + a ≈ x)
shift-moves {a} a≉0 x e = a≉0 (begin
  a                ≈⟨ solve 2 (λ a x → a := (x :+ a) :- x) refl a x ⟩
  (x + a) - x      ≈⟨ +-congʳ e ⟩
  x - x            ≈⟨ -‿inverseʳ x ⟩
  0#               ∎)

module CharacteristicTwo (two : 1# + 1# ≈ 0#) where

  double : ∀ x → x + x ≈ 0#
  double x = begin
    x + x            ≈⟨ solve 1 (λ x → x :+ x := (con (+ 1) :+ con (+ 1)) :* x) refl x ⟩
    (1# + 1#) * x    ≈⟨ *-congʳ two ⟩
    0# * x           ≈⟨ zeroˡ x ⟩
    0#               ∎

  -- Dₐf takes the same value at x and at x + a.
  char-two-collision : ∀ {f} → Congruent f → ∀ a x → D a f (x + a) ≈ D a f x
  char-two-collision {f} cong a x = begin
    f ((x + a) + a) - f (x + a)   ≈⟨ +-congʳ (cong (trans (+-assoc x a a) (trans (+-congˡ (double a)) (+-identityʳ x)))) ⟩
    f x - f (x + a)               ≈⟨ solve 2 (λ p q → p :- q := (q :- p) :+ (con (+ 1) :+ con (+ 1)) :* (p :- q)) refl (f x) (f (x + a)) ⟩
    (f (x + a) - f x) + (1# + 1#) * (f x - f (x + a)) ≈⟨ +-congˡ (trans (*-congʳ two) (zeroˡ _)) ⟩
    (f (x + a) - f x) + 0#        ≈⟨ +-identityʳ _ ⟩
    f (x + a) - f x               ∎
