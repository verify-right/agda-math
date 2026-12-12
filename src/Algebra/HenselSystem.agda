{-# OPTIONS --safe --without-K #-}
-- One multivariate Hensel (Newton) step with explicit witnesses, over any
-- commutative ring, for systems given as sparse term lists
-- (`Certificate.Macaulay.SPoly`). No multivariate polynomial ring is used.
--
-- First-order Taylor identity. For q ∈ A, a point a and a direction h,
--   (a + q·h)^e = a^e + q·(dₑ(a)·h) + q²·rₑ(a, h)            (`pow-expand`)
-- with dₑ(a) = e·a^(e−1) and rₑ given by recursion on e. Multiplying such
-- expansions gives, for a monomial x^γ and the partials ∂ⱼ x^γ,
--   (a + q·h)^γ = a^γ + q·Σⱼ ∂ⱼx^γ(a)·hⱼ + q²·R_γ(a, h)     (`mono-expand`),
-- and summing over terms, for F ∈ SPoly,
--   F(a + q·h) = F(a) + q·Σⱼ Jⱼ(a)·hⱼ + q²·R_F(a, h)        (`eval-expand`),
-- where Jⱼ(a) = ∂ⱼF(a) (`jac`) does not depend on h.
-- Formal partials on term lists, ∂ⱼ(c·x^γ) = (c·γⱼ)·x^(γ − eⱼ) (`partial`),
-- evaluate to these entries (`eval-partial`).
--
-- Newton step (`lift`). Let F = (F₁, …, F_m) in k variables, J = (∂ⱼFᵢ(a)),
-- q = π·q′, and suppose
--   F(a) = q·t,   J·V = I + π·W.
-- For h = −V·t the point a + q·h satisfies
--   F(a + q·h) = (π·q)·(−W·t + q′·R_F(a, h)),
-- so it is a zero modulo π·q and agrees with a modulo q.
-- Uniqueness (`unique`). If U·J = I + π·W′ (a left inverse modulo π) and
-- a, a + q·d are both zeros modulo π·q, then q·d is divisible by π·q with
-- explicit quotient U·(s′ − s) − W′·d − q′·U·R_F(a, d).
--
-- This is a finite constructive lifting step with explicit witnesses; it
-- is not the general theorem that complete local rings are henselian.
-- The univariate case with Hasse derivatives is `Algebra.HenselStep`.
-- Constructive counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Deep/Et/Hensel.lean and
--   lean/OAI/NumberTheory/Transcendence/Deep/RZ/Hensel.lean
--   (one Jacobian lifting step).
-- Reference: D. Eisenbud, Commutative Algebra with a View Toward Algebraic
--   Geometry, GTM 150, Springer, 1995, Chapter 7 (Hensel's lemma).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.HenselSystem {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Relation.Binary.PropositionalEquality as P
open import Certificate.Macaulay isRing using (Ring; Exp; mono; SPoly; evalS)
open CommutativeRing Ring using (_+_; _*_; -_; _-_; 0#; 1#; zeroˡ; *-assoc)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (∑-distrib-+) renaming (sum-replicate-zero to zeros)
import Matrix.Base (CommutativeRing.semiring Ring) as MB
open MB using (Matrix; _·_; I; sum; sum-cong-≋; *-distribˡ-sum; delta-left)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)
open import Data.Integer.Base using (+_)
open P.≡-Reasoning

------------------------------------------------------------------------
-- Ring facts

private
  -- Σⱼ xⱼ·(−yⱼ) = −Σⱼ xⱼ·yⱼ.
  dot-neg : ∀ {n} (x y : Fin n → A) → sum (λ j → x j * - y j) ≡ - sum (λ j → x j * y j)
  dot-neg {zero} x y = solve 0 (con (+ 0) := :- con (+ 0)) refl
  dot-neg {suc n} x y = trans (cong (_+_ (x F.zero * - y F.zero)) (dot-neg (λ j → x (F.suc j)) (λ j → y (F.suc j))))
    (solve 3 (λ a b s → a :* (:- b) :+ (:- s) := :- (a :* b :+ s)) refl (x F.zero) (y F.zero) (sum (λ j → x (F.suc j) * y (F.suc j))))

  -- Σₗ (Iᵢₗ + π·Wᵢₗ)·tₗ = tᵢ + π·Σₗ Wᵢₗ·tₗ.
  near-identity : ∀ {n} (π : A) (W : Matrix n n) (t : Fin n → A) i →
    sum (λ l → (I i l + π * W i l) * t l) ≡ t i + π * sum (λ l → W i l * t l)
  near-identity {n} π W t i = begin
    sum (λ l → (I i l + π * W i l) * t l)               ≡⟨ sum-cong-≋ {n} (λ l → solve 4 (λ e p w x → (e :+ p :* w) :* x := e :* x :+ p :* (w :* x)) refl (I i l) π (W i l) (t l)) ⟩
    sum (λ l → I i l * t l + π * (W i l * t l))         ≡⟨ ∑-distrib-+ (λ l → I i l * t l) (λ l → π * (W i l * t l)) ⟩
    sum (λ l → I i l * t l) + sum (λ l → π * (W i l * t l)) ≡⟨ cong₂ _+_ (delta-left i t) (sym (*-distribˡ-sum π (λ l → W i l * t l))) ⟩
    t i + π * sum (λ l → W i l * t l)                   ∎

------------------------------------------------------------------------
-- First-order Taylor expansion

-- Exponent derivatives, partials and Jacobian entries (independent of q).

-- dₑ(a) = e·a^(e−1).
dpow : ℕ → A → A
dpow zero a = 0#
dpow (suc e) a = dpow e a * a + a ^ e

-- ∂ⱼ x^γ at a.
∂ : ∀ {k} → Fin k → Exp k → Vec A k → A
∂ F.zero (e ∷ es) (x ∷ xs) = dpow e x * mono es xs
∂ (F.suc j) (e ∷ es) (x ∷ xs) = x ^ e * ∂ j es xs

-- The linear part Σⱼ ∂ⱼx^γ(a)·hⱼ.
linear : ∀ {k} → Exp k → Vec A k → Vec A k → A
linear {k} γ a h = sum {k} (λ j → ∂ j γ a * lookup h j)

-- Jacobian entry ∂ⱼF(a), linear part and remainder of a term list.
jac : ∀ {k} → SPoly k → Vec A k → Fin k → A
jac [] a j = 0#
jac ((c , γ) ∷ p) a j = c * ∂ j γ a + jac p a j

linearS : ∀ {k} → SPoly k → Vec A k → Vec A k → A
linearS [] a h = 0#
linearS ((c , γ) ∷ p) a h = c * linear γ a h + linearS p a h

linearS-jac : ∀ {k} (p : SPoly k) a h → linearS p a h ≡ sum {k} (λ j → jac p a j * lookup h j)
linearS-jac {k} [] a h = trans (sym (zeros k)) (sum-cong-≋ {k} (λ j → sym (zeroˡ (lookup h j))))
linearS-jac {k} ((c , γ) ∷ p) a h = begin
  c * linear γ a h + linearS p a h
    ≡⟨ cong₂ _+_ (*-distribˡ-sum c (λ j → ∂ j γ a * lookup h j)) (linearS-jac p a h) ⟩
  sum {k} (λ j → c * (∂ j γ a * lookup h j)) + sum {k} (λ j → jac p a j * lookup h j)
    ≡⟨ sym (∑-distrib-+ (λ j → c * (∂ j γ a * lookup h j)) (λ j → jac p a j * lookup h j)) ⟩
  sum {k} (λ j → c * (∂ j γ a * lookup h j) + jac p a j * lookup h j)
    ≡⟨ sum-cong-≋ {k} (λ j → solve 4 (λ c d e y → c :* (d :* y) :+ e :* y := (c :* d :+ e) :* y) refl c (∂ j γ a) (jac p a j) (lookup h j)) ⟩
  sum {k} (λ j → jac ((c , γ) ∷ p) a j * lookup h j) ∎

------------------------------------------------------------------------
-- Formal partial derivatives of term lists

-- The integer e as a ring element: dₑ(1) = e·1.
ν : ℕ → A
ν e = dpow e 1#

-- Lower exponent j by one, and the old exponent j as a ring element.
lower : ∀ {k} → Fin k → Exp k → Exp k
lower F.zero (e ∷ es) = Data.Nat.Base.pred e ∷ es
lower (F.suc j) (e ∷ es) = e ∷ lower j es

factor : ∀ {k} → Fin k → Exp k → A
factor F.zero (e ∷ es) = ν e
factor (F.suc j) (e ∷ es) = factor j es

-- ∂ⱼ(c·x^γ) = (c·γⱼ)·x^(γ − eⱼ).
partial : ∀ {k} → Fin k → SPoly k → SPoly k
partial j [] = []
partial j ((c , γ) ∷ p) = (c * factor j γ , lower j γ) ∷ partial j p

private
  one-pow : ∀ n → 1# ^ n ≡ 1#
  one-pow zero = refl
  one-pow (suc n) = trans (cong (1# *_) (one-pow n)) (solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl)

  -- dₑ(x) = (e·1)·x^(e−1).
  dpow-closed : ∀ e x → dpow e x ≡ ν e * x ^ Data.Nat.Base.pred e
  dpow-closed zero x = sym (zeroˡ 1#)
  dpow-closed (suc zero) x = solve 1 (λ x → con (+ 0) :* x :+ con (+ 1) := (con (+ 0) :* con (+ 1) :+ con (+ 1)) :* con (+ 1)) refl x
  dpow-closed (suc (suc e)) x = begin
    dpow (suc e) x * x + x * x ^ e                    ≡⟨ cong (λ z → z * x + x * x ^ e) (dpow-closed (suc e) x) ⟩
    (ν (suc e) * x ^ e) * x + x * x ^ e              ≡⟨ solve 3 (λ n x y → (n :* y) :* x :+ x :* y := (n :* con (+ 1) :+ con (+ 1)) :* (x :* y)) refl (ν (suc e)) x (x ^ e) ⟩
    (ν (suc e) * 1# + 1#) * (x * x ^ e)              ≡⟨ cong (λ z → (ν (suc e) * 1# + z) * (x * x ^ e)) (sym (one-pow (suc e))) ⟩
    (ν (suc e) * 1# + 1# ^ suc e) * (x * x ^ e)      ∎

  ∂-closed : ∀ {k} (j : Fin k) γ a → ∂ j γ a ≡ factor j γ * mono (lower j γ) a
  ∂-closed F.zero (e ∷ es) (x ∷ xs) = trans (cong (_* mono es xs) (dpow-closed e x)) (*-assoc (ν e) _ (mono es xs))
  ∂-closed (F.suc j) (e ∷ es) (x ∷ xs) = trans (cong (x ^ e *_) (∂-closed j es xs))
    (solve 3 (λ y f m → y :* (f :* m) := f :* (y :* m)) refl (x ^ e) (factor j es) (mono (lower j es) xs))

-- The formal partial evaluates to the Jacobian entry.
eval-partial : ∀ {k} (j : Fin k) p a → evalS (partial j p) a ≡ jac p a j
eval-partial j [] a = refl
eval-partial j ((c , γ) ∷ p) a = cong₂ _+_
  (trans (*-assoc c (factor j γ) (mono (lower j γ) a)) (cong (c *_) (sym (∂-closed j γ a))))
  (eval-partial j p a)

module Taylor (q : A) where

  rpow : ℕ → A → A → A
  rpow zero a h = 0#
  rpow (suc e) a h = dpow e a * h * h + rpow e a h * (a + q * h)

  pow-expand : ∀ e a h → (a + q * h) ^ e ≡ a ^ e + q * (dpow e a * h) + q * q * rpow e a h
  pow-expand zero a h = solve 2 (λ q h → con (+ 1) := con (+ 1) :+ q :* (con (+ 0) :* h) :+ q :* q :* con (+ 0)) refl q h
  pow-expand (suc e) a h = trans (cong ((a + q * h) *_) (pow-expand e a h))
    (solve 6 (λ a q h p d r → (a :+ q :* h) :* (p :+ q :* (d :* h) :+ q :* q :* r)
                            := a :* p :+ q :* ((d :* a :+ p) :* h) :+ q :* q :* (d :* h :* h :+ r :* (a :+ q :* h)))
      refl a q h (a ^ e) (dpow e a) (rpow e a h))

  -- a + q·h, coordinatewise.
  shift : ∀ {k} → Vec A k → Vec A k → Vec A k
  shift = zipWith (λ x y → x + q * y)

  remainder : ∀ {k} → Exp k → Vec A k → Vec A k → A
  remainder [] [] [] = 0#
  remainder (e ∷ es) (x ∷ xs) (y ∷ ys) =
    (dpow e x * y) * (linear es xs ys + q * remainder es xs ys) + x ^ e * remainder es xs ys
    + rpow e x y * mono es (shift xs ys)

  private
    linear-cons : ∀ {k} e (es : Exp k) x xs y ys →
      linear (e ∷ es) (x ∷ xs) (y ∷ ys) ≡ (dpow e x * mono es xs) * y + x ^ e * linear es xs ys
    linear-cons {k} e es x xs y ys = cong (_+_ ((dpow e x * mono es xs) * y))
      (trans (sum-cong-≋ {k} (λ j → *-assoc (x ^ e) (∂ j es xs) (lookup ys j)))
             (sym (*-distribˡ-sum (x ^ e) (λ j → ∂ j es xs * lookup ys j))))

  mono-expand : ∀ {k} (γ : Exp k) a h → mono γ (shift a h) ≡ mono γ a + q * linear γ a h + q * q * remainder γ a h
  mono-expand [] [] [] = solve 1 (λ q → con (+ 1) := con (+ 1) :+ q :* con (+ 0) :+ q :* q :* con (+ 0)) refl q
  mono-expand (e ∷ es) (x ∷ xs) (y ∷ ys) = begin
    (x + q * y) ^ e * Y
      ≡⟨ cong (_* Y) (pow-expand e x y) ⟩
    (x0 + q * x1 + q * q * x2) * Y
      ≡⟨ solve 5 (λ a b c q y → (a :+ q :* b :+ q :* q :* c) :* y := (a :+ q :* b) :* y :+ q :* q :* (c :* y)) refl x0 x1 x2 q Y ⟩
    (x0 + q * x1) * Y + q * q * (x2 * Y)
      ≡⟨ cong (λ z → (x0 + q * x1) * z + q * q * (x2 * Y)) (mono-expand es xs ys) ⟩
    (x0 + q * x1) * (y0 + q * y1 + q * q * y2) + q * q * (x2 * Y)
      ≡⟨ solve 9 (λ a b c q y z w Y d → (a :+ q :* (d :* y)) :* (z :+ q :* w :+ q :* q :* c) :+ q :* q :* (b :* Y)
                                     := a :* z :+ q :* ((d :* z) :* y :+ a :* w) :+ q :* q :* ((d :* y) :* (w :+ q :* c) :+ a :* c :+ b :* Y))
           refl x0 x2 y2 q y y0 y1 Y (dpow e x) ⟩
    x0 * y0 + q * ((dpow e x * y0) * y + x0 * y1) + q * q * remainder (e ∷ es) (x ∷ xs) (y ∷ ys)
      ≡⟨ cong (λ z → x0 * y0 + q * z + q * q * remainder (e ∷ es) (x ∷ xs) (y ∷ ys)) (sym (linear-cons e es x xs y ys)) ⟩
    x0 * y0 + q * linear (e ∷ es) (x ∷ xs) (y ∷ ys) + q * q * remainder (e ∷ es) (x ∷ xs) (y ∷ ys) ∎
    where
    Y = mono es (shift xs ys)
    x0 = x ^ e
    x1 = dpow e x * y
    x2 = rpow e x y
    y0 = mono es xs
    y1 = linear es xs ys
    y2 = remainder es xs ys

  remainderS : ∀ {k} → SPoly k → Vec A k → Vec A k → A
  remainderS [] a h = 0#
  remainderS ((c , γ) ∷ p) a h = c * remainder γ a h + remainderS p a h

  eval-expand′ : ∀ {k} (p : SPoly k) a h → evalS p (shift a h) ≡ evalS p a + q * linearS p a h + q * q * remainderS p a h
  eval-expand′ [] a h = solve 1 (λ q → con (+ 0) := con (+ 0) :+ q :* con (+ 0) :+ q :* q :* con (+ 0)) refl q
  eval-expand′ ((c , γ) ∷ p) a h = trans (cong₂ (λ u v → c * u + v) (mono-expand γ a h) (eval-expand′ p a h))
    (solve 8 (λ c m l r e L R q → c :* (m :+ q :* l :+ q :* q :* r) :+ (e :+ q :* L :+ q :* q :* R)
                               := (c :* m :+ e) :+ q :* (c :* l :+ L) :+ q :* q :* (c :* r :+ R))
      refl c (mono γ a) (linear γ a h) (remainder γ a h) (evalS p a) (linearS p a h) (remainderS p a h) q)

  -- F(a + q·h) = F(a) + q·Σⱼ ∂ⱼF(a)·hⱼ + q²·R_F(a, h).
  eval-expand : ∀ {k} (p : SPoly k) a h →
    evalS p (shift a h) ≡ evalS p a + q * sum {k} (λ j → jac p a j * lookup h j) + q * q * remainderS p a h
  eval-expand p a h = trans (eval-expand′ p a h) (cong (λ z → evalS p a + q * z + q * q * remainderS p a h) (linearS-jac p a h))

------------------------------------------------------------------------
-- The Newton step for a system and uniqueness of lifts

module System {m k} (F : Fin m → SPoly k) (a : Vec A k) (π q′ : A) where
  q : A
  q = π * q′
  open Taylor q public

  J : Matrix m k
  J i j = jac (F i) a j

  module _ (t : Matrix m 1) (V : Matrix k m) (W : Matrix m m) where

    -- The correction h = −V·t.
    correction : Vec A k
    correction = tabulate (λ j → - (V · t) j F.zero)

    witness : Fin m → A
    witness i = - (W · t) i F.zero + q′ * remainderS (F i) a correction

    lift : (∀ i → evalS (F i) a ≡ q * t i F.zero) → (∀ i l → (J · V) i l ≡ I i l + π * W i l) →
      ∀ i → evalS (F i) (shift a correction) ≡ (π * q) * witness i
    lift root unit i = begin
      evalS (F i) (shift a h)
        ≡⟨ eval-expand (F i) a h ⟩
      evalS (F i) a + q * sum {k} (λ j → J i j * lookup h j) + q * q * R
        ≡⟨ cong₂ (λ u v → u + q * v + q * q * R) (root i) Jh ⟩
      q * t i F.zero + q * - (t i F.zero + π * Wt) + q * q * R
        ≡⟨ solve 5 (λ π q′ t w r → π :* q′ :* t :+ π :* q′ :* (:- (t :+ π :* w)) :+ π :* q′ :* (π :* q′) :* r
                                := (π :* (π :* q′)) :* (:- w :+ q′ :* r)) refl π q′ (t i F.zero) Wt R ⟩
      (π * q) * witness i ∎
      where
      h = correction
      R = remainderS (F i) a h
      Wt = (W · t) i F.zero
      -- Σⱼ Jᵢⱼ·hⱼ = −((J·V)·t)ᵢ = −(tᵢ + π·(W·t)ᵢ).
      Jh : sum {k} (λ j → J i j * lookup h j) ≡ - (t i F.zero + π * Wt)
      Jh = begin
        sum {k} (λ j → J i j * lookup h j)
          ≡⟨ sum-cong-≋ {k} (λ j → cong (J i j *_) (lookup∘tabulate (λ j → - (V · t) j F.zero) j)) ⟩
        sum {k} (λ j → J i j * - (V · t) j F.zero)
          ≡⟨ dot-neg (J i) (λ j → (V · t) j F.zero) ⟩
        - (J · (V · t)) i F.zero
          ≡⟨ cong -_ (sym (MB.·-assoc J V t i F.zero)) ⟩
        - ((J · V) · t) i F.zero
          ≡⟨ cong -_ (sum-cong-≋ {m} (λ l → cong (_* t l F.zero) (unit i l))) ⟩
        - sum {m} (λ l → (I i l + π * W i l) * t l F.zero)
          ≡⟨ cong -_ (near-identity π W (λ l → t l F.zero) i) ⟩
        - (t i F.zero + π * Wt) ∎

  -- Two zeros a and a + q·d modulo π·q agree modulo π·q when J has a left
  -- inverse U modulo π.
  module _ (U : Matrix k m) (W′ : Matrix k k) (d : Vec A k) (s s′ : Fin m → A) where

    quotient : Fin k → A
    quotient j = sum {m} (λ i → U j i * (s′ i - s i)) - sum {k} (λ l → W′ j l * lookup d l)
                 - q′ * sum {m} (λ i → U j i * remainderS (F i) a d)

    unique : (∀ i → evalS (F i) a ≡ (π * q) * s i) → (∀ i → evalS (F i) (shift a d) ≡ (π * q) * s′ i) →
      (∀ j l → (U · J) j l ≡ I j l + π * W′ j l) → ∀ j → q * lookup d j ≡ (π * q) * quotient j
    unique root root′ unit j = begin
      q * dj
        ≡⟨ solve 6 (λ q π dj w s r → q :* dj := q :* (dj :+ π :* w) :+ q :* q :* r :- q :* (π :* w) :- q :* q :* r) refl q π dj W′d S UR ⟩
      q * (dj + π * W′d) + q * q * UR - q * (π * W′d) - q * q * UR
        ≡⟨ cong (λ z → q * z + q * q * UR - q * (π * W′d) - q * q * UR) (sym UJd) ⟩
      q * UJd′ + q * q * UR - q * (π * W′d) - q * q * UR
        ≡⟨ cong (λ z → z - q * (π * W′d) - q * q * UR) combine ⟩
      (π * q) * S - q * (π * W′d) - q * q * UR
        ≡⟨ solve 6 (λ π q′ s w r dj → (π :* (π :* q′)) :* s :- (π :* q′) :* (π :* w) :- (π :* q′) :* (π :* q′) :* r
                                    := (π :* (π :* q′)) :* (s :- w :- q′ :* r)) refl π q′ S W′d UR dj ⟩
      (π * q) * quotient j ∎
      where
      dj = lookup d j
      dcol : Matrix k 1
      dcol l _ = lookup d l
      W′d = sum {k} (λ l → W′ j l * lookup d l)
      S = sum {m} (λ i → U j i * (s′ i - s i))
      UR = sum {m} (λ i → U j i * remainderS (F i) a d)
      Jd : Fin m → A
      Jd i = sum {k} (λ l → J i l * lookup d l)
      UJd′ = sum {m} (λ i → U j i * Jd i)
      -- U·(J·d) = (U·J)·d = d + π·W′·d.
      UJd : UJd′ ≡ dj + π * W′d
      UJd = trans (sym (MB.·-assoc U J dcol j F.zero))
        (trans (sum-cong-≋ {k} (λ l → cong (_* lookup d l) (unit j l))) (near-identity π W′ (lookup d) j))
      -- q·(J·d)ᵢ + q²·Rᵢ = (π·q)·(s′ᵢ − sᵢ), summed against U.
      pointwise : ∀ i → q * Jd i + q * q * remainderS (F i) a d ≡ (π * q) * (s′ i - s i)
      pointwise i = begin
        q * Jd i + q * q * Ri
          ≡⟨ solve 4 (λ f l r e → l :+ r := (e :- f) :+ (f :+ l :+ r :- e)) refl (evalS (F i) a) (q * Jd i) (q * q * Ri) (evalS (F i) (shift a d)) ⟩
        (evalS (F i) (shift a d) - evalS (F i) a) + (evalS (F i) a + q * Jd i + q * q * Ri - evalS (F i) (shift a d))
          ≡⟨ cong₂ (λ u v → u + (v - evalS (F i) (shift a d))) (cong₂ _-_ (root′ i) (root i)) (sym (eval-expand (F i) a d)) ⟩
        ((π * q) * s′ i - (π * q) * s i) + (evalS (F i) (shift a d) - evalS (F i) a′)
          ≡⟨ solve 4 (λ p x y e → (p :* x :- p :* y) :+ (e :- e) := p :* (x :- y)) refl (π * q) (s′ i) (s i) (evalS (F i) (shift a d)) ⟩
        (π * q) * (s′ i - s i) ∎
        where
        Ri = remainderS (F i) a d
        a′ = shift a d
      combine : q * UJd′ + q * q * UR ≡ (π * q) * S
      combine = begin
        q * UJd′ + q * q * UR
          ≡⟨ cong₂ _+_ (*-distribˡ-sum q (λ i → U j i * Jd i)) (*-distribˡ-sum (q * q) (λ i → U j i * remainderS (F i) a d)) ⟩
        sum {m} (λ i → q * (U j i * Jd i)) + sum {m} (λ i → q * q * (U j i * remainderS (F i) a d))
          ≡⟨ sym (∑-distrib-+ (λ i → q * (U j i * Jd i)) (λ i → q * q * (U j i * remainderS (F i) a d))) ⟩
        sum {m} (λ i → q * (U j i * Jd i) + q * q * (U j i * remainderS (F i) a d))
          ≡⟨ sum-cong-≋ {m} (λ i → trans (solve 4 (λ q u l r → q :* (u :* l) :+ q :* q :* (u :* r) := u :* (q :* l :+ q :* q :* r)) refl q (U j i) (Jd i) (remainderS (F i) a d))
                                    (trans (cong (U j i *_) (pointwise i))
                                      (solve 3 (λ u p x → u :* (p :* x) := p :* (u :* x)) refl (U j i) (π * q) (s′ i - s i)))) ⟩
        sum {m} (λ i → (π * q) * (U j i * (s′ i - s i)))
          ≡⟨ sym (*-distribˡ-sum (π * q) (λ i → U j i * (s′ i - s i))) ⟩
        (π * q) * S ∎
