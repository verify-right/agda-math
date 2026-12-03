{-# OPTIONS --safe --without-K #-}
-- Smith normal form of integer matrices of any shape and rank.
-- `smith A` returns D with a certificate U·A·V = D (U, V invertible over
-- ℤ, with their inverses) and a proof that D is in Smith form: diagonal,
-- with positive entries d₁, …, d_r followed by zeros, each dividing all
-- later entries.
module Integer.Smith where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed
  using (_∣_; divides; _∣?_; ∣-trans; ∣m∣∣m; ∣m∣n⇒∣m+n; ∣n⇒∣m*n; ∣m⇒∣m*n)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (any?)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no; ¬?)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Integer.Operations
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Block ZP.+-*-commutativeRing using (rows; cols; scale-rows)
open import Matrix.Equivalence ZP.+-*-commutativeRing
open import Matrix.Corner ZP.+-*-commutativeRing

-- D = diag(d₁ + 1, …) as nested corners; `zeros` closes a block of zeros.
data Smith : ∀ {m n} → Matrix m n → Set where
  no-rows : ∀ {n} (A : Matrix 0 n) → Smith A
  no-cols : ∀ {m} (A : Matrix m 0) → Smith A
  zeros : ∀ {m n} (A : Matrix m n) → A ≋ O → Smith A
  pivot : ∀ {m n} {A : Matrix (suc m) (suc n)} (d : ℕ) (D : Matrix m n) →
    A ≋ corner (+ suc d) D → (∀ i j → + suc d ∣ D i j) → Smith D → Smith A

record Result {m n} (A : Matrix m n) : Set where
  field
    D : Matrix m n
    equivalent : Equivalent A D
    normal : Smith D
open Result public

------------------------------------------------------------------------
-- Divisibility

∣-sum : ∀ {k} d (f : Fin k → ℤ) → (∀ l → d ∣ f l) → d ∣ sum f
∣-sum {zero} d f h = divides (+ 0) (sym (ZP.*-zeroˡ d))
∣-sum {suc k} d f h = ∣m∣n⇒∣m+n (h zero) (∣-sum d (λ l → f (suc l)) (λ l → h (suc l)))

-- If d divides every entry of A, it divides every entry of U·A·V.
∣-sandwich : ∀ {m k l n} d (U : Matrix m k) (A : Matrix k l) (V : Matrix l n) →
  (∀ i j → d ∣ A i j) → ∀ i j → d ∣ (U · A · V) i j
∣-sandwich d U A V h i j = ∣-sum d _ (λ p → ∣m⇒∣m*n (V p j) (∣-sum d _ (λ q → ∣n⇒∣m*n (U i q) (h q p))))

-- The Bézout gcd of a ≠ 0 and b is smaller than |a| unless a divides b.
smaller : ∀ {a b} (B : Bezout a b) → a ≢ + 0 → ¬ (a ∣ b) → Bezout.gcd B < ∣ a ∣
smaller (bezout g (+ 0) b′ s t refl b≡ u) nz nd = ⊥-elim (nz (ZP.*-zeroʳ (+ g)))
smaller (bezout g (+ 1) b′ s t refl refl u) nz nd = ⊥-elim (nd (divides b′ (l (+ g) b′)))
  where
  l : ∀ g b′ → g ℤ.* b′ ≡ b′ ℤ.* (g ℤ.* + 1)
  l = solve-∀
smaller (bezout g -[1+ 0 ] b′ s t refl refl u) nz nd = ⊥-elim (nd (divides (- b′) (l (+ g) b′)))
  where
  l : ∀ g b′ → g ℤ.* b′ ≡ (- b′) ℤ.* (g ℤ.* - + 1)
  l = solve-∀
smaller (bezout zero (+ suc (suc k)) b′ s t refl b≡ u) nz nd = ⊥-elim (nz refl)
smaller (bezout (suc g) (+ suc (suc k)) b′ s t refl b≡ u) nz nd =
  NP.m<m*n (suc g) (suc (suc k)) (s≤s (s≤s z≤n))
smaller (bezout zero -[1+ suc k ] b′ s t refl b≡ u) nz nd = ⊥-elim (nz refl)
smaller (bezout (suc g) -[1+ suc k ] b′ s t refl b≡ u) nz nd =
  NP.m<m*n (suc g) (suc (suc k)) (s≤s (s≤s z≤n))

nonzero : ∀ {a b} (B : Bezout a b) → a ≢ + 0 → + Bezout.gcd B ≢ + 0
nonzero (bezout zero a′ b′ s t refl b≡ u) nz e = nz refl
nonzero (bezout (suc g) a′ b′ s t a≡ b≡ u) nz ()

------------------------------------------------------------------------
-- The pivot loop on matrices with nonzero top-left entry.

record Reduced {m n} (B : Matrix (suc m) (suc n)) : Set where
  field
    C : Matrix (suc m) (suc n)
    to-C : Equivalent B C
    g : ℕ
    rest : Matrix m n
    shape : C ≋ corner (+ suc g) rest
    divides-rest : ∀ i j → + suc g ∣ rest i j
open Reduced

reduced-trans : ∀ {m n} {B B′ : Matrix (suc m) (suc n)} → Equivalent B B′ → Reduced B′ → Reduced B
reduced-trans e r = record
  { C = C r ; to-C = eq-trans e (to-C r) ; g = g r ; rest = rest r
  ; shape = shape r ; divides-rest = divides-rest r }

private
  cancel : ∀ q p → q ℤ.* p ℤ.+ (- q) ℤ.* p ≡ + 0
  cancel = solve-∀

  vanish : ∀ x p (d : p ∣ x) → x ℤ.+ (- _∣_.quotient d) ℤ.* p ≡ + 0
  vanish x p (divides q refl) = cancel q p

  bound-step : ∀ {g a f} → g < a → a < suc f → g < f
  bound-step g<a a<sf = NP.<-≤-trans g<a (ℕ.s≤s⁻¹ a<sf)

  neg-one : ∀ x → - + 1 ℤ.* x ≡ - x
  neg-one = solve-∀

  add-top : ∀ x y → + 1 ℤ.* x ℤ.+ + 1 ℤ.* y ≡ x ℤ.+ y
  add-top = solve-∀

  -- Decide "every entry of f is divisible by p" from the failed search.
  all-divisible : ∀ {k} p (f : Fin k → ℤ) → ¬ (∃ λ i → ¬ (p ∣ f i)) → ∀ i → p ∣ f i
  all-divisible p f none i with p ∣? f i
  ... | yes d = d
  ... | no nd = ⊥-elim (none (i , nd))

  all-divisible₂ : ∀ {m n} p (f : Fin m → Fin n → ℤ) →
    ¬ (∃ λ i → ∃ λ j → ¬ (p ∣ f i j)) → ∀ i j → p ∣ f i j
  all-divisible₂ p f none i = all-divisible p (f i) (λ { (j , nd) → none (i , j , nd) })

-- Make the pivot positive once it divides everything.
finish : ∀ {m n} (B C : Matrix (suc m) (suc n)) (rest : Matrix m n) → Equivalent B C →
  ∀ p → C ≋ corner p rest → p ≢ + 0 → (∀ i j → p ∣ rest i j) → Reduced B
finish B C rest e (+ 0) shape nz div = ⊥-elim (nz refl)
finish B C rest e (+ suc k) shape nz div = record
  { C = C ; to-C = e ; g = k ; rest = rest ; shape = shape ; divides-rest = div }
finish B C rest e -[1+ k ] shape nz div = record
  { C = scale-rows (- + 1) zero C
  ; to-C = eq-row-step (scale-row minus-one zero) e
  ; g = k ; rest = rest
  ; shape = flipped
  ; divides-rest = λ i j → ∣-trans ∣m∣∣m (div i j)
  }
  where
  flipped : scale-rows (- + 1) zero C ≋ corner (+ suc k) rest
  flipped zero zero = trans (cong (λ x → - + 1 ℤ.* x) (shape zero zero)) (neg-one -[1+ k ])
  flipped zero (suc j) = cong (λ x → - + 1 ℤ.* x) (shape zero (suc j))
  flipped (suc i) zero = shape (suc i) zero
  flipped (suc i) (suc j) = shape (suc i) (suc j)

loop : ∀ {m n} fuel (B : Matrix (suc m) (suc n)) → ∣ B zero zero ∣ < fuel → B zero zero ≢ + 0 → Reduced B
loop zero B () nz
loop (suc f) B bound nz with any? (λ i → ¬? (B zero zero ∣? B (suc i) zero))
... | yes (i , bad) = reduced-trans (eq-row-step op refl-equivalent) (loop f B′ bound′ nz′)
  where
  Bz = bezout-of (B zero zero) (B (suc i) zero)
  P = bezout-pair _ _ Bz
  op = block-row P {zero} {suc i} (λ ())
  B′ = rows (Pair.forward P) zero (suc i) B
  top : B′ zero zero ≡ + Bezout.gcd Bz
  top = bezout-top Bz
  bound′ : ∣ B′ zero zero ∣ < f
  bound′ = subst (λ x → ∣ x ∣ < f) (sym top) (bound-step (smaller Bz nz bad) bound)
  nz′ : B′ zero zero ≢ + 0
  nz′ e = nonzero Bz nz (trans (sym top) e)
... | no col-ok with any? (λ j → ¬? (B zero zero ∣? B zero (suc j)))
...   | yes (j , bad) = reduced-trans (eq-col-step op refl-equivalent) (loop f B′ bound′ nz′)
  where
  Bz = bezout-of (B zero zero) (B zero (suc j))
  P = bezout-pair _ _ Bz
  op = block-col P {zero} {suc j} (λ ())
  B′ = cols (Pair.forward P) zero (suc j) B
  top : B′ zero zero ≡ + Bezout.gcd Bz
  top = bezout-top Bz
  bound′ : ∣ B′ zero zero ∣ < f
  bound′ = subst (λ x → ∣ x ∣ < f) (sym top) (bound-step (smaller Bz nz bad) bound)
  nz′ : B′ zero zero ≢ + 0
  nz′ e = nonzero Bz nz (trans (sym top) e)
...   | no row-ok = interior
  where
  p = B zero zero
  col-div = all-divisible p (λ i → B (suc i) zero) col-ok
  row-div = all-divisible p (λ j → B zero (suc j)) row-ok
  S₁ = sweep-rows (λ i → - _∣_.quotient (col-div i)) B
  S₂ = sweep-cols (λ j → - _∣_.quotient (row-div j)) S₁
  to-S₂ : Equivalent B S₂
  to-S₂ = eq-col-step (sweep-col _) (eq-row-step (sweep-row _) refl-equivalent)
  rest₀ : Matrix _ _
  rest₀ i j = S₂ (suc i) (suc j)
  shape₀ : S₂ ≋ corner p rest₀
  shape₀ zero zero = refl
  shape₀ zero (suc j) = vanish _ p (row-div j)
  shape₀ (suc i) zero = vanish _ p (col-div i)
  shape₀ (suc i) (suc j) = refl
  interior : Reduced B
  interior with any? (λ i → any? (λ j → ¬? (p ∣? rest₀ i j)))
  ... | no ok = finish B S₂ rest₀ to-S₂ p shape₀ nz (all-divisible₂ p rest₀ ok)
  ... | yes (i , j , bad) = reduced-trans (eq-col-step op′ (eq-row-step op to-S₂)) (loop f T′ bound′ nz′)
    where
    op = block-row add-pair {zero} {suc i} (λ ())
    T = rows (Pair.forward add-pair) zero (suc i) S₂
    T₀₀ : T zero zero ≡ p
    T₀₀ = trans (add-top (S₂ zero zero) (S₂ (suc i) zero)) (trans (cong (λ x → p ℤ.+ x) (shape₀ (suc i) zero)) (ZP.+-identityʳ p))
    T₀ⱼ : T zero (suc j) ≡ rest₀ i j
    T₀ⱼ = trans (add-top (S₂ zero (suc j)) (S₂ (suc i) (suc j))) (trans (cong (λ x → x ℤ.+ rest₀ i j) (shape₀ zero (suc j))) (ZP.+-identityˡ _))
    Bz = bezout-of (T zero zero) (T zero (suc j))
    P = bezout-pair _ _ Bz
    op′ = block-col P {zero} {suc j} (λ ())
    T′ = cols (Pair.forward P) zero (suc j) T
    top : T′ zero zero ≡ + Bezout.gcd Bz
    top = bezout-top Bz
    nzT : T zero zero ≢ + 0
    nzT e = nz (trans (sym T₀₀) e)
    badT : ¬ (T zero zero ∣ T zero (suc j))
    badT d = bad (subst₂ _∣_ T₀₀ T₀ⱼ d)
      where open E using (subst₂)
    bound′ : ∣ T′ zero zero ∣ < f
    bound′ = subst (λ x → ∣ x ∣ < f) (sym top)
      (bound-step (subst (λ x → Bezout.gcd Bz < ∣ x ∣) T₀₀ (smaller Bz nzT badT)) bound)
    nz′ : T′ zero zero ≢ + 0
    nz′ e = nonzero Bz nzT (trans (sym top) e)

------------------------------------------------------------------------
-- Moving a nonzero entry to the top left.

record Front {m n} (B : Matrix (suc m) (suc n)) (i : Fin (suc m)) (j : Fin (suc n)) : Set where
  field
    moved : Matrix (suc m) (suc n)
    to-moved : Equivalent B moved
    corner-entry : moved zero zero ≡ B i j
open Front

private
  pick-second : ∀ x y → + 0 ℤ.* x ℤ.+ + 1 ℤ.* y ≡ y
  pick-second = solve-∀

-- Swap column j to the front, then row i.
front : ∀ {m n} (B : Matrix (suc m) (suc n)) i j → Front B i j
front {m} {n} B i j = record
  { moved = rowswap i B₁
  ; to-moved = row-equiv i (col-equiv j)
  ; corner-entry = trans (row-entry i B₁) (col-entry j i)
  }
  where
  colswap : Fin (suc n) → Matrix (suc m) (suc n) → Matrix (suc m) (suc n)
  colswap zero X = X
  colswap (suc j) X = cols (Pair.forward swap-pair) zero (suc j) X
  rowswap : Fin (suc m) → Matrix (suc m) (suc n) → Matrix (suc m) (suc n)
  rowswap zero X = X
  rowswap (suc i) X = rows (Pair.forward swap-pair) zero (suc i) X
  B₁ = colswap j B
  col-equiv : ∀ j → Equivalent B (colswap j B)
  col-equiv zero = refl-equivalent
  col-equiv (suc j) = eq-col-step (block-col swap-pair {zero} {suc j} (λ ())) refl-equivalent
  col-entry : ∀ j i → colswap j B i zero ≡ B i j
  col-entry zero i = refl
  col-entry (suc j) i = pick-second (B i zero) (B i (suc j))
  row-equiv : ∀ i → Equivalent B B₁ → Equivalent B (rowswap i B₁)
  row-equiv zero e = e
  row-equiv (suc i) e = eq-row-step (block-row swap-pair {zero} {suc i} (λ ())) e
  row-entry : ∀ i (X : Matrix (suc m) (suc n)) → rowswap i X zero zero ≡ X i zero
  row-entry zero X = refl
  row-entry (suc i) X = pick-second (X zero zero) (X (suc i) zero)

------------------------------------------------------------------------
-- The algorithm.

smith : ∀ {m n} (A : Matrix m n) → Result A
smith {zero} A = record { D = A ; equivalent = refl-equivalent ; normal = no-rows A }
smith {suc m} {zero} A = record { D = A ; equivalent = refl-equivalent ; normal = no-cols A }
smith {suc m} {suc n} A with any? (λ i → any? (λ j → ¬? (A i j ZP.≟ + 0)))
... | no none = record { D = A ; equivalent = refl-equivalent ; normal = zeros A all-zero }
  where
  all-zero : A ≋ O
  all-zero i j with A i j ZP.≟ + 0
  ... | yes e = e
  ... | no ne = ⊥-elim (none (i , j , ne))
... | yes (i , j , nz) = record
  { D = corner (+ suc (g R)) (D sub)
  ; equivalent = eq-trans (to-moved F)
      (eq-trans (equivalent-≋ (to-C R) (shape R)) (corner-equivalent (+ suc (g R)) (equivalent sub)))
  ; normal = pivot (g R) (D sub) ≋-refl divides-D (normal sub)
  }
  where
  F = front A i j
  R = loop (suc ∣ moved F zero zero ∣) (moved F) (s≤s NP.≤-refl) (λ e → nz (trans (sym (corner-entry F)) e))
  sub = smith (rest R)
  divides-D : ∀ i j → + suc (g R) ∣ D sub i j
  divides-D i j = subst (+ suc (g R) ∣_) (certificate (equivalent sub) i j)
    (∣-sandwich _ (left-factor (equivalent sub)) (rest R) (right-factor (equivalent sub)) (divides-rest R) i j)

------------------------------------------------------------------------
-- Consequences of the Smith form.

open import Data.Fin.Base using (toℕ)

-- Entries off the diagonal vanish.
off-diagonal : ∀ {m n} {A : Matrix m n} → Smith A → ∀ i j → toℕ i ≢ toℕ j → A i j ≡ + 0
off-diagonal (no-rows A) () j ne
off-diagonal (no-cols A) i () ne
off-diagonal (zeros A z) i j ne = z i j
off-diagonal (pivot d D e div s) zero zero ne = ⊥-elim (ne refl)
off-diagonal (pivot d D e div s) zero (suc j) ne = e zero (suc j)
off-diagonal (pivot d D e div s) (suc i) zero ne = e (suc i) zero
off-diagonal (pivot d D e div s) (suc i) (suc j) ne =
  trans (e (suc i) (suc j)) (off-diagonal s i j (λ eq → ne (cong suc eq)))
