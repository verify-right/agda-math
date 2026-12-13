{-# OPTIONS --safe --without-K #-}
-- Gao decoding of evaluation codes, evaluation side.
--
-- Let x₁, …, x_n be distinct points of a field, m = Π(X − xᵢ), and let a be
-- the interpolant of a received word y (a(xᵢ) = y(xᵢ); the interpolant is
-- a parameter). The code consists of the evaluations of the polynomials f
-- with deg f < k₀. The Hamming distance of f from y is the number of
-- points where f(xᵢ) ≠ y(xᵢ) (`Word.distance`).
--
-- * `complete`: if deg f < k₀, the distance is ≤ e and n ≥ k₀ + 2e, then
--   any result (r, t) of the early-stopped Euclid run
--   `RationalReconstruction.reconstruct` on (m, a) with k = k₀ + e satisfies
--   r = f·t. The error locator E = Π_{f(xᵢ) ≠ y(xᵢ)} (X − xᵢ) has degree ≤ e
--   and m ∣ E·(a − f), because E·(a − f) vanishes at every xᵢ.
-- * `Gao.gao`: divide r by t and accept the quotient if it has degree < k₀
--   and distance ≤ e. `gao-sound`: an accepted word is such a codeword.
--   `gao-complete`: every codeword within distance e is returned.
-- * `unique-codeword`: if n ≥ k₀ + 2e, at most one codeword lies within
--   distance e of y, since two of them agree with y, hence with each other,
--   on at least n − 2e ≥ k₀ points. `gao-agrees` combines both.
-- * `Erasures`: puncturing the erased positions reduces errors and erasures
--   to the same theorems on the remaining points; the radius is
--   k₀ + 2e + |erasures| ≤ n (`erasure-complete`, `erasure-unique`).
-- The Euclidean run enters only through the record `Result`, so the proofs
-- hold for any run and do not normalise it; `GaoRun` instantiates it.
-- Not covered: Lagrange interpolation of y (the interpolant is assumed).
-- Reference: S. Gao, A new algorithm for decoding Reed–Solomon codes, in
--   Communications, Information and Network Security, Kluwer, 2003, 55–68;
--   R. M. Roth, Introduction to Coding Theory, Cambridge University Press,
--   2006, Section 5.2 (decoding radius with errors and erasures).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Codes.GaoDecoding {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
import Ring.IntegerSolver polyRing as P
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
open import Algebra.Polynomial.Roots isField _≟_ using (lin; eval-lin; pow; root-factor; module Domain)
open import Algebra.Polynomial.RationalReconstruction isField _≟_ inverse 1≢0
  using (Below; below; vanish; below-mono; degree-below; below-degree; below-+; below-neg; reconstruct; Result; decode-with; div)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using ()
  renaming (*-assoc to *-assocᴬ; *-identityʳ to *-idʳᴬ; zeroˡ to zeroˡᴬ; zeroʳ to zeroʳᴬ)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length; map; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Properties as ListP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
open import Relation.Nullary using (¬_; yes; no; does; Dec)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

private
  integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 (trans (sym (*-idʳᴬ a))
    (trans (cong (a *_) (sym (proj₂ (inverse b b≢0))))
      (trans (sym (*-assocᴬ a b b′)) (trans (cong (_* b′) ab≡0) (zeroˡᴬ b′)))))
    where b′ = proj₁ (inverse b b≢0)

open Domain 1≢0 integral using (Roots; factors; total; Distinct; factors-degree; product-divides; degree-*; roots-bound)

------------------------------------------------------------------------
-- The vanishing polynomial of a list of points

rootsOf : List A → Roots
rootsOf = map (_, 1)

vanishing : List A → Poly
vanishing xs = factors (rootsOf xs)

total-rootsOf : ∀ xs → total (rootsOf xs) ≡ length xs
total-rootsOf [] = refl
total-rootsOf (x ∷ xs) = cong suc (total-rootsOf xs)

vanishing-degree : ∀ xs → Degree (vanishing xs) (length xs)
vanishing-degree xs = subst (Degree (vanishing xs)) (total-rootsOf xs) (factors-degree (rootsOf xs))

distinct-rootsOf : ∀ {xs} → AllPairs _≢_ xs → Distinct (rootsOf xs)
distinct-rootsOf d = AllPairsP.map⁺ (AllPairs.map id d)

-- The vanishing polynomial vanishes on its points.
eval-vanishing : ∀ {xs x} → x ∈ xs → eval (vanishing xs) x ≡ 0#
eval-vanishing {b ∷ bs} (here refl) = trans (eval-* (pow (lin b) 1) (vanishing bs) b)
  (trans (cong (_* eval (vanishing bs) b) (trans (eval-* (lin b) (const 1#) b)
    (trans (cong (_* eval (const 1#) b) (trans (eval-lin b b) (solve 1 (λ b → b :+ :- b := con (+ 0)) refl b)))
      (zeroˡᴬ _)))) (zeroˡᴬ _))
eval-vanishing {b ∷ bs} {x} (there x∈) = trans (eval-* (pow (lin b) 1) (vanishing bs) x)
  (trans (cong (eval (pow (lin b) 1) x *_) (eval-vanishing x∈)) (zeroʳᴬ _))

------------------------------------------------------------------------
-- Hamming distance from a received word

module Word (y : A → A) where

  P : Poly → A → Set
  P f x = ¬ (eval f x ≡ y x)

  P? : ∀ f x → _
  P? f x = ¬? (eval f x ≟ y x)

  -- The points where f disagrees with y.
  bad : Poly → List A → List A
  bad f xs = filter (P? f) xs

  distance : Poly → List A → ℕ
  distance f xs = length (bad f xs)

  bad-distinct : ∀ f {xs} → AllPairs _≢_ xs → AllPairs _≢_ (bad f xs)
  bad-distinct f d = AllPairsP.filter⁺ (P? f) d

  -- Gao's locator argument: E·(a − f) vanishes at every point.
  locator-divides : ∀ {xs} → AllPairs _≢_ xs → ∀ a f → (∀ {x} → x ∈ xs → eval a x ≡ y x) →
    ∃ λ c → (vanishing (bad f xs) *ₚ (a +ₚ (-ₚ f))) ≈ₚ c *ₚ vanishing xs
  locator-divides {xs} dist a f ia with product-divides (vanishing (bad f xs) *ₚ (a +ₚ (-ₚ f))) (rootsOf xs)
    (distinct-rootsOf dist) (divs xs (λ m → m))
    where
    G : Poly
    G = vanishing (bad f xs) *ₚ (a +ₚ (-ₚ f))
    -- G vanishes at x ∈ xs: at a bad point through E, elsewhere through a − f.
    zero-at : ∀ {x} → x ∈ xs → eval G x ≡ 0#
    zero-at {x} m with eval f x ≟ y x
    ... | no ne = trans (eval-* (vanishing (bad f xs)) (a +ₚ (-ₚ f)) x)
      (trans (cong (_* _) (eval-vanishing (∈-filter⁺ (P? f) m ne))) (zeroˡᴬ _))
    ... | yes e = trans (eval-* (vanishing (bad f xs)) (a +ₚ (-ₚ f)) x)
      (trans (cong (eval (vanishing (bad f xs)) x *_) (trans (eval-+ a (-ₚ f) x)
        (trans (cong₂ _+_ (ia m) (eval-neg f x)) (trans (cong (_+ _) (sym e)) (solve 1 (λ u → u :+ :- u := con (+ 0)) refl (eval f x))))))
        (zeroʳᴬ _))
    one : ∀ {x} → x ∈ xs → pow (lin x) 1 ∣ G
    one {x} m = divides (_∣_.quotient r) (≈-trans (_∣_.equation r) (*-congʳ (_∣_.quotient r) (≈-sym (CommutativeRing.*-identityʳ polyRing (lin x)))))
      where r = root-factor x G (zero-at m)
    divs : ∀ ys → (∀ {x} → x ∈ ys → x ∈ xs) → All (λ r → pow (lin (proj₁ r)) (proj₂ r) ∣ G) (rootsOf ys)
    divs [] sub = []
    divs (x ∷ ys) sub = one (sub (here refl)) ∷ divs ys (λ m → sub (there m))
  ... | divides c e = c , e

------------------------------------------------------------------------
-- Completeness of the Euclidean step

complete : ∀ {xs a y f k₀ e} → AllPairs _≢_ xs → (∀ {x} → x ∈ xs → eval a x ≡ y x) → Below f k₀ →
  Word.distance y f xs ≤ e → (le : k₀ ℕ.+ e ℕ.+ e ≤ length xs) →
  (R : Result (vanishing xs) a (length xs) (k₀ ℕ.+ e)) → Result.r R ≈ₚ f *ₚ Result.t R
complete {xs} {a} {y} {f} {k₀} {e} dist ia Bf d≤e le R =
  decode-with {E = vanishing (Word.bad y f xs)} {c = proj₁ (Word.locator-divides y dist a f ia)} (vanishing-degree xs) le R Bf
    (below-mono (s≤s d≤e) (degree-below (vanishing-degree (Word.bad y f xs))))
    (degree-nonzero (vanishing-degree (Word.bad y f xs))) (proj₂ (Word.locator-divides y dist a f ia))

------------------------------------------------------------------------
-- Division is unique: f·t = q·t + rem with rem below deg t forces f = q

quotient-unique : ∀ {t d f q rem} → Degree t d → Below rem d → f *ₚ t ≈ₚ q *ₚ t +ₚ rem → (f ≈ₚ q) × (rem ≈ₚ [])
quotient-unique {t} {d} {f} {q} {rem} Dt Br eq = go (view (f +ₚ (-ₚ q)))
  where
  eqd : (f +ₚ (-ₚ q)) *ₚ t ≈ₚ rem
  eqd = ≈-trans (P.solve 3 (λ f q t → (f P.:+ P.:- q) P.:* t P.:= f P.:* t P.:+ P.:- (q P.:* t)) ≈-refl f q t)
    (≈-trans (+-cong {f *ₚ t} {q *ₚ t +ₚ rem} {(-ₚ (q *ₚ t))} {(-ₚ (q *ₚ t))} eq ≈-refl)
      (P.solve 2 (λ qt rem → (qt P.:+ rem) P.:+ P.:- qt P.:= rem) ≈-refl (q *ₚ t) rem))
  go : View (f +ₚ (-ₚ q)) → (f ≈ₚ q) × (rem ≈ₚ [])
  go (zero-poly z) = sub-zero f q z , ≈-trans (≈-sym eqd) (zero-* {f +ₚ (-ₚ q)} t z)
  go (degree e₀ E _) = ⊥-elim (ℕP.<⇒≱ (below-degree (degree-cong eqd (degree-* E Dt)) Br) (ℕP.m≤n+m d e₀))

------------------------------------------------------------------------
-- The decoder: divide, then accept only a codeword within distance e

guard : ∀ {P X : Set} → Dec P → Maybe X → Maybe X
guard (yes _) m = m
guard (no _) _ = nothing

guard-yes : ∀ {P X : Set} (d : Dec P) → P → (m : Maybe X) → guard d m ≡ m
guard-yes (yes _) _ m = refl
guard-yes (no ¬p) p m = ⊥-elim (¬p p)

guard-just : ∀ {P X : Set} (d : Dec P) {m : Maybe X} {z} → guard d m ≡ just z → P × m ≡ just z
guard-just (yes p) eq = p , eq

below? : ∀ p n → Dec (Below p n)
below? p n = go (view p)
  where
  go : View p → Dec (Below p n)
  go (zero-poly z) = yes (below λ i _ → at z i)
  go (degree d D _) with d ℕP.<? n
  ... | yes lt = yes (below-mono lt (degree-below D))
  ... | no ¬lt = no (λ B → ¬lt (below-degree D B))

below-≈ : ∀ {p q n} → p ≈ₚ q → Below p n → Below q n
below-≈ e B = below λ i le → trans (sym (at e i)) (vanish B i le)

module Decoder (y : A → A) (xs : List A) (k₀ e : ℕ) where
  open Word y

  distance-≈ : ∀ {f g} → f ≈ₚ g → distance f xs ≡ distance g xs
  distance-≈ {f} {g} eq = cong length (ListP.filter-≐ (P? f) (P? g)
    ((λ pf eg → pf (trans (eval-cong _ eq) eg)) , (λ pg ef → pg (trans (sym (eval-cong _ eq)) ef))) xs)

  -- Accept q if it is a codeword (deg < k₀) within distance e of y.
  check : Poly → Maybe Poly
  check q = guard (below? q k₀) (guard (distance q xs ℕP.≤? e) (just q))

  finishFrom : Poly → Poly → Maybe Poly
  finishFrom q rem = guard (rem ≈? []) (check q)

  -- r/t if t divides r, accepted by `check`.
  finish : ∀ {t d} → Poly → Degree t d → Maybe Poly
  finish {t} r Dt = finishFrom (proj₁ (div r t Dt)) (proj₁ (proj₂ (div r t Dt)))

  finishFrom-sound : ∀ {q rem z} → finishFrom q rem ≡ just z → (rem ≈ₚ []) × Below z k₀ × distance z xs ≤ e × z ≡ q
  finishFrom-sound {q} {rem} eq with guard-just (rem ≈? []) eq
  ... | rem0 , ck with guard-just (below? q k₀) ck
  ...   | bq , ck′ with guard-just (distance q xs ℕP.≤? e) ck′
  ...     | dq , refl = rem0 , bq , dq , refl

  finish-sound : ∀ {t d r z} (Dt : Degree t d) → finish r Dt ≡ just z → (proj₁ (proj₂ (div r t Dt)) ≈ₚ []) × Below z k₀ × distance z xs ≤ e × z ≡ proj₁ (div r t Dt)
  finish-sound {t} {d} {r} Dt eq = finishFrom-sound {proj₁ (div r t Dt)} {proj₁ (proj₂ (div r t Dt))} eq

  finishFrom-complete : ∀ {f q rem} → f ≈ₚ q → rem ≈ₚ [] → Below f k₀ → distance f xs ≤ e → finishFrom q rem ≡ just q
  finishFrom-complete {f} {q} {rem} fq r0 Bf d≤ = trans (guard-yes (rem ≈? []) r0 (check q))
    (trans (guard-yes (below? q k₀) (below-≈ fq Bf) _) (guard-yes (distance q xs ℕP.≤? e) (subst (_≤ e) (distance-≈ fq) d≤) (just q)))

  -- If r = f·t then `finish` returns f.
  finish-complete : ∀ {t d r f} (Dt : Degree t d) → r ≈ₚ f *ₚ t → Below f k₀ → distance f xs ≤ e →
    Σ Poly λ q → finish r Dt ≡ just q × q ≈ₚ f
  finish-complete {t} {d} {r} {f} Dt rft Bf d≤ = q , finishFrom-complete (proj₁ fq) (proj₂ fq) Bf d≤ , ≈-sym (proj₁ fq)
    where
    dv = div r t Dt
    q = proj₁ dv
    rem = proj₁ (proj₂ dv)
    eqdiv : r ≈ₚ q *ₚ t +ₚ rem
    eqdiv = proj₁ (proj₂ (proj₂ dv))
    fq : (f ≈ₚ q) × (rem ≈ₚ [])
    fq = quotient-unique Dt (proj₂ (proj₂ (proj₂ dv))) (≈-trans (≈-sym rft) eqdiv)

------------------------------------------------------------------------
-- Gao's decoder on the points xs

module Gao (y : A → A) (xs : List A) (a : Poly) (k₀ e : ℕ) (le : k₀ ℕ.+ e ℕ.+ e ≤ length xs)
  (R : Result (vanishing xs) a (length xs) (k₀ ℕ.+ e)) where
  open Word y
  open Decoder y xs k₀ e

  gao-from : View (Result.t R) → Maybe Poly
  gao-from (zero-poly _) = nothing
  gao-from (degree d D _) = finish (Result.r R) D

  -- The decoder output: a codeword within distance e of y, if the
  -- Euclidean run finds one.
  gao : Maybe Poly
  gao = gao-from (view (Result.t R))

  -- Soundness: whatever is returned has degree < k₀ and is within distance e.
  gao-from-sound : ∀ {z} (V : View (Result.t R)) → gao-from V ≡ just z → Below z k₀ × distance z xs ≤ e
  gao-from-sound (degree d D _) eq = proj₁ (proj₂ (fs)) , proj₁ (proj₂ (proj₂ fs))
    where fs = finish-sound {Result.t R} {d} {Result.r R} D eq

  gao-sound : ∀ {z} → gao ≡ just z → Below z k₀ × distance z xs ≤ e
  gao-sound = gao-from-sound (view (Result.t R))

  -- Completeness: a codeword f within distance e is returned.
  gao-from-complete : ∀ {f} (V : View (Result.t R)) → Result.r R ≈ₚ f *ₚ Result.t R → Below f k₀ → distance f xs ≤ e →
    Σ Poly λ q → gao-from V ≡ just q × q ≈ₚ f
  gao-from-complete (zero-poly z) rft Bf d≤ = ⊥-elim (Result.t-nonzero R z)
  gao-from-complete {f} (degree d D _) rft Bf d≤ = finish-complete {r = Result.r R} {f = f} D rft Bf d≤

  gao-complete : ∀ {f} → AllPairs _≢_ xs → (∀ {x} → x ∈ xs → eval a x ≡ y x) → Below f k₀ → distance f xs ≤ e →
    Σ Poly λ q → gao ≡ just q × q ≈ₚ f
  gao-complete {f} dist ia Bf d≤ = gao-from-complete (view (Result.t R)) (complete {xs} {a} {y} {f} {k₀} {e} dist ia Bf d≤ le R) Bf d≤


------------------------------------------------------------------------
-- Unique decoding: at most one codeword within distance e when n ≥ k₀ + 2e

private
  open import Data.List.Properties using (filter-accept; filter-reject)
  open import Data.Nat.Tactic.RingSolver using (solve-∀)

  len-mono : ∀ {P : A → Set} (P? : ∀ x → Dec (P x)) x xs → length (filter P? xs) ≤ length (filter P? (x ∷ xs))
  len-mono P? x xs with P? x
  ... | yes _ = ℕP.n≤1+n _
  ... | no _ = ℕP.≤-refl

  len-acc : ∀ {P : A → Set} (P? : ∀ x → Dec (P x)) {x} xs → P x → length (filter P? (x ∷ xs)) ≡ suc (length (filter P? xs))
  len-acc P? xs p = cong length (filter-accept P? p)

  bump : ∀ n b b′ a bx b′x ax → n ≤ b ℕ.+ (b′ ℕ.+ a) → b ≤ bx → b′ ≤ b′x → a ≤ ax →
    (suc b ≤ bx ⊎ suc b′ ≤ b′x ⊎ suc a ≤ ax) → suc n ≤ bx ℕ.+ (b′x ℕ.+ ax)
  bump n b b′ a bx b′x ax ih hb hb′ ha (inj₁ s) = ℕP.≤-trans (s≤s ih) (ℕP.+-mono-≤ s (ℕP.+-mono-≤ hb′ ha))
  bump n b b′ a bx b′x ax ih hb hb′ ha (inj₂ (inj₁ s)) =
    ℕP.≤-trans (s≤s ih) (ℕP.≤-trans (ℕP.≤-reflexive (sym (ℕP.+-suc b (b′ ℕ.+ a)))) (ℕP.+-mono-≤ hb (ℕP.+-mono-≤ s ha)))
  bump n b b′ a bx b′x ax ih hb hb′ ha (inj₂ (inj₂ s)) =
    ℕP.≤-trans (s≤s ih) (ℕP.≤-trans (ℕP.≤-reflexive (trans (sym (ℕP.+-suc b (b′ ℕ.+ a))) (cong (b ℕ.+_) (sym (ℕP.+-suc b′ a)))))
      (ℕP.+-mono-≤ hb (ℕP.+-mono-≤ hb′ s)))

  CoverLen : ∀ y f g → List A → Set
  CoverLen y f g xs = length xs ≤
    length (Word.bad y f xs) ℕ.+ (length (Word.bad y g xs) ℕ.+ length (filter (λ x → eval f x ≟ eval g x) xs))

  cover-step : ∀ y f g x xs → CoverLen y f g xs → Dec (eval f x ≡ y x) → Dec (eval g x ≡ y x) → CoverLen y f g (x ∷ xs)
  cover-step y f g x xs ih (no nf) _ = bump _ _ _ _ _ _ _ ih (ℕP.≤-trans (ℕP.n≤1+n _) s1)
      (len-mono (Word.P? y g) x xs) (len-mono (λ z → eval f z ≟ eval g z) x xs) (inj₁ s1)
    where s1 = ℕP.≤-reflexive (sym (len-acc (Word.P? y f) xs nf))
  cover-step y f g x xs ih (yes ef) (no ng) = bump _ _ _ _ _ _ _ ih (len-mono (Word.P? y f) x xs)
      (ℕP.≤-trans (ℕP.n≤1+n _) s2) (len-mono (λ z → eval f z ≟ eval g z) x xs) (inj₂ (inj₁ s2))
    where s2 = ℕP.≤-reflexive (sym (len-acc (Word.P? y g) xs ng))
  cover-step y f g x xs ih (yes ef) (yes eg) = bump _ _ _ _ _ _ _ ih (len-mono (Word.P? y f) x xs)
      (len-mono (Word.P? y g) x xs) (ℕP.≤-trans (ℕP.n≤1+n _) s3) (inj₂ (inj₂ s3))
    where s3 = ℕP.≤-reflexive (sym (len-acc (λ z → eval f z ≟ eval g z) xs (trans ef (sym eg))))

  -- Every point is bad for f, bad for g, or a point where f and g agree.
  count-cover : ∀ y f g xs → CoverLen y f g xs
  count-cover y f g [] = z≤n
  count-cover y f g (x ∷ xs) = cover-step y f g x xs (count-cover y f g xs) (eval f x ≟ y x) (eval g x ≟ y x)

  comm3 : ∀ k e → k ℕ.+ e ℕ.+ e ≡ e ℕ.+ (e ℕ.+ k)
  comm3 = solve-∀

unique-codeword : ∀ {y xs k₀ e f g} → AllPairs _≢_ xs → Below f k₀ → Below g k₀ →
  Word.distance y f xs ≤ e → Word.distance y g xs ≤ e → k₀ ℕ.+ e ℕ.+ e ≤ length xs → f ≈ₚ g
unique-codeword {y} {xs} {k₀} {e} {f} {g} dist Bf Bg df dg le = go (view (f +ₚ (-ₚ g)))
  where
  agree : List A
  agree = filter (λ x → eval f x ≟ eval g x) xs
  go : View (f +ₚ (-ₚ g)) → f ≈ₚ g
  go (zero-poly z) = sub-zero f g z
  go (degree d D _) = ⊥-elim (ℕP.<⇒≱ d<k₀ k₀≤d)
    where
    d<k₀ : d ℕ.< k₀
    d<k₀ = below-degree D (below-+ Bf (below-neg Bg))
    roots : All (λ x → eval (f +ₚ (-ₚ g)) x ≡ 0#) agree
    roots = All.tabulate λ {x} m → trans (eval-+ f (-ₚ g) x) (trans (cong (_+_ (eval f x)) (eval-neg g x))
      (trans (cong (_+ _) (proj₂ (∈-filter⁻ (λ z → eval f z ≟ eval g z) {xs = xs} m))) (solve 1 (λ u → u :+ :- u := con (+ 0)) refl (eval g x))))
    ra : length agree ≤ d
    ra = roots-bound agree D (AllPairsP.filter⁺ (λ z → eval f z ≟ eval g z) dist) roots
    total≤ : length xs ≤ e ℕ.+ (e ℕ.+ d)
    total≤ = ℕP.≤-trans (count-cover y f g xs) (ℕP.+-mono-≤ df (ℕP.+-mono-≤ dg ra))
    k₀≤d : k₀ ≤ d
    k₀≤d = ℕP.+-cancelˡ-≤ e _ _ (ℕP.+-cancelˡ-≤ e _ _ (ℕP.≤-trans (ℕP.≤-reflexive (sym (comm3 k₀ e))) (ℕP.≤-trans le total≤)))

-- The decoder with the Euclidean run of `reconstruct` (computable instance).
module GaoRun (y : A → A) (xs : List A) (a : Poly) (k₀ e : ℕ) (le : k₀ ℕ.+ e ℕ.+ e ≤ length xs) =
  Gao y xs a k₀ e le (reconstruct (vanishing xs) a (length xs) (k₀ ℕ.+ e) (vanishing-degree xs) (ℕP.≤-trans (ℕP.m≤m+n (k₀ ℕ.+ e) e) le))

-- A returned word is the unique codeword within distance e.
gao-agrees : ∀ {y xs a k₀ e le R z f} → AllPairs _≢_ xs → Gao.gao y xs a k₀ e le R ≡ just z →
  Below f k₀ → Word.distance y f xs ≤ e → z ≈ₚ f
gao-agrees {y} {xs} {a} {k₀} {e} {le} {R} dist eq Bf df with Gao.gao-sound y xs a k₀ e le R eq
... | Bz , dz = unique-codeword {y} {xs} {k₀} {e} dist Bz Bf dz df le

------------------------------------------------------------------------
-- Errors and erasures by puncturing
--
-- Erased positions (a decidable set Er, known to the receiver) carry no
-- information. Delete them from the point list and decode the punctured
-- word: the code restricted to the remaining points has length
-- n − |Er ∩ xs|, so Gao's bound k₀ + 2e ≤ length (keep xs) reads
-- k₀ + 2e + |erased| ≤ n, the errors-and-erasures radius.

module Erasures (Er : A → Set) (Er? : ∀ x → Dec (Er x)) where
  private open import Data.List.Properties using (filter-accept; filter-reject)

  keep : List A → List A
  keep xs = filter (λ x → ¬? (Er? x)) xs

  erased : List A → List A
  erased xs = filter Er? xs

  split-step : ∀ x xs → Dec (Er x) →
    length (keep xs) ℕ.+ length (erased xs) ≡ length xs →
    length (keep (x ∷ xs)) ℕ.+ length (erased (x ∷ xs)) ≡ length (x ∷ xs)
  split-step x xs (yes e) ih = trans (cong₂ ℕ._+_ (cong length (filter-reject (λ z → ¬? (Er? z)) (λ n → n e))) (len-acc Er? xs e))
    (trans (ℕP.+-suc _ _) (cong suc ih))
  split-step x xs (no ne) ih = trans (cong₂ ℕ._+_ (len-acc (λ z → ¬? (Er? z)) xs ne) (cong length (filter-reject Er? ne)))
    (cong suc ih)

  length-split : ∀ xs → length (keep xs) ℕ.+ length (erased xs) ≡ length xs
  length-split [] = refl
  length-split (x ∷ xs) = split-step x xs (Er? x) (length-split xs)

  -- Errors and erasures: the punctured decoder succeeds when
  -- (errors off the erased set) ≤ e and k₀ + 2e + |erased| ≤ n.
  radius : ∀ {k₀ e xs} → k₀ ℕ.+ e ℕ.+ e ℕ.+ length (erased xs) ≤ length xs → k₀ ℕ.+ e ℕ.+ e ≤ length (keep xs)
  radius {k₀} {e} {xs} le = ℕP.+-cancelʳ-≤ (length (erased xs)) _ _
    (subst (k₀ ℕ.+ e ℕ.+ e ℕ.+ length (erased xs) ≤_) (sym (length-split xs)) le)

  erasure-complete : ∀ {y xs a k₀ e f} (le : k₀ ℕ.+ e ℕ.+ e ℕ.+ length (erased xs) ≤ length xs) →
    (R : Result (vanishing (keep xs)) a (length (keep xs)) (k₀ ℕ.+ e)) →
    AllPairs _≢_ xs → (∀ {x} → x ∈ keep xs → eval a x ≡ y x) → Below f k₀ → Word.distance y f (keep xs) ≤ e →
    Σ Poly λ q → Gao.gao y (keep xs) a k₀ e (radius {k₀} {e} {xs} le) R ≡ just q × q ≈ₚ f
  erasure-complete {y} {xs} {a} {k₀} {e} le R dist ia Bf d≤ =
    Gao.gao-complete y (keep xs) a k₀ e (radius {k₀} {e} {xs} le) R (AllPairsP.filter⁺ (λ x → ¬? (Er? x)) dist) ia Bf d≤

  -- At most one codeword is consistent with the unerased positions within e errors.
  erasure-unique : ∀ {y xs k₀ e f g} → k₀ ℕ.+ e ℕ.+ e ℕ.+ length (erased xs) ≤ length xs → AllPairs _≢_ xs →
    Below f k₀ → Below g k₀ → Word.distance y f (keep xs) ≤ e → Word.distance y g (keep xs) ≤ e → f ≈ₚ g
  erasure-unique {y} {xs} {k₀} {e} le dist Bf Bg df dg =
    unique-codeword {y} {keep xs} {k₀} {e} (AllPairsP.filter⁺ (λ x → ¬? (Er? x)) dist) Bf Bg df dg (radius {k₀} {e} {xs} le)
