{-# OPTIONS --safe --without-K #-}
-- The prime-power CRT block form as actual monic remainders.
--
-- Write a polynomial of degree < (k+1)h in k+1 coefficient blocks,
-- w = x₀ + X^h x₁ + ⋯ + X^{kh} z (each block of length h, z last), and put
-- t = X^h. With
--   Φ = 1 + t + ⋯ + t^k                   (= Φ_{p^e} for p = k+1, h = p^(e−1)),
-- the remainders of monic division (`Polynomial.Monic`) are
--   w mod Φ        = Σ_{i<k} tⁱ (xᵢ − z)   (`phi-remainder`),
--   w mod (t − 1)  = x₀ + ⋯ + x_{k−1} + z   (`cycle-remainder`).
-- These are the two output blocks of `Algebra.PrimePowerBlock.Blocks.crt`
-- (Mahatab–Sampath, arXiv:1401.7696v3, Lemma 2.5, block matrix (1.2)).
--
-- Proof. Both identities hold after evaluation at every point, by an
-- induction over blocks in Horner form (`phi-identity`, `cycle-identity`;
-- `phi-identity` is `NumberTheory.CyclotomicBlockReduction.top-reduction`
-- in Horner form, `cycle-identity` has the explicit quotient of suffix sums
-- that `NumberTheory.GeometricSum.homogenize-divides` leaves existential).
-- Over an integral domain with decidable equality and arbitrarily long
-- lists of distinct points, equal evaluations give equal coefficients
-- (`coefficients`, from `Polynomial.Roots.IntegralDomain.roots-bound`), and
-- `Polynomial.Monic.unique` identifies the remainder.
--
-- Remainder composition: if g divides f (explicit cofactor, `Divides`),
-- then (w mod f) mod g = w mod g (`remainder-compose`), from the two
-- division identities and an explicit quotient Q_f·c + Q_g. Products use
-- `Polynomial.Convolution`. `phi-divides` and `cycle-divides` give
-- X^((k+1)h) − 1 = Φ·(X^h − 1).
--
-- The coefficient step is where the assumptions enter; over rings with
-- zero divisors or few points the remainder identities still hold, but this
-- proof does not apply. ℤ satisfies the assumptions
-- (`NumberTheory.PrimePowerRemaindersExample`).
open import Algebra.Bundles using (CommutativeRing)
module NumberTheory.PrimePowerRemainders {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; concat; map; replicate; zipWith; padRight; tabulate)
open import Data.Fin.Base using (toℕ)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as Eq
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Vector semiring using (eval; _^_; eval-append)
open import Polynomial.Hasse commutativeSemiring using (eval-zeros)
open import Polynomial.Convolution R using (convolution; convolution-eval; prefix-tabulate)
open import Algebra.Properties.Semiring.Exp semiring using (^-homo-*; ^-assocʳ)
import Polynomial.DenseLaws R as D
import Polynomial.Roots R as Roots
import Polynomial.Monic R as M
import Polynomial.MonicEvaluation R as ME
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

------------------------------------------------------------------------
-- Block expressions in Horner form, for t and values a₀, …, a_{k−1}, z.

-- a₀ + t(a₁ + ⋯ + t(a_{k−1} + t z))
horner : ∀ {k} → Carrier → Vec Carrier k → Carrier → Carrier
horner t []       z = z
horner t (a ∷ as) z = a + t * horner t as z

-- a₀ + ⋯ + a_{k−1} + z
total : ∀ {k} → Vec Carrier k → Carrier → Carrier
total []       z = z
total (a ∷ as) z = a + total as z

-- Σ_i tⁱ (a_{i+1} + ⋯ + a_{k−1} + z): the quotient by t − 1.
suffixes : ∀ {k} → Carrier → Vec Carrier k → Carrier → Carrier
suffixes t []       z = 0#
suffixes t (a ∷ as) z = total as z + t * suffixes t as z

-- Σ_{i<k} tⁱ (aᵢ − z)
reduced : ∀ {k} → Carrier → Vec Carrier k → Carrier → Carrier
reduced t []       z = 0#
reduced t (a ∷ as) z = (a - z) + t * reduced t as z

-- 1 + t + ⋯ + t^k
phi : ℕ → Carrier → Carrier
phi k t = horner t (replicate k 1#) 1#

phi-identity : ∀ {k} t (as : Vec Carrier k) z → horner t as z ≈ reduced t as z + z * phi k t
phi-identity t [] z = solve 1 (λ z → z := con (+ 0) :+ z :* con (+ 1)) refl z
phi-identity {suc k} t (a ∷ as) z = trans (+-congˡ (*-congˡ (phi-identity t as z)))
  (solve 5 (λ a t r z f → a :+ t :* (r :+ z :* f) := (a :- z :+ t :* r) :+ z :* (con (+ 1) :+ t :* f))
    refl a t (reduced t as z) z (phi k t))

cycle-identity : ∀ {k} t (as : Vec Carrier k) z → horner t as z ≈ suffixes t as z * (t - 1#) + total as z
cycle-identity t [] z = solve 2 (λ t z → z := con (+ 0) :* (t :- con (+ 1)) :+ z) refl t z
cycle-identity t (a ∷ as) z = trans (+-congˡ (*-congˡ (cycle-identity t as z)))
  (solve 4 (λ a t q s → a :+ t :* (q :* (t :- con (+ 1)) :+ s) := (s :+ t :* q) :* (t :- con (+ 1)) :+ (a :+ s))
    refl a t (suffixes t as z) (total as z))

horner-congʳ : ∀ {k} t (as : Vec Carrier k) {z z′} → z ≈ z′ → horner t as z ≈ horner t as z′
horner-congʳ t [] e = e
horner-congʳ t (a ∷ as) e = +-congˡ (*-congˡ (horner-congʳ t as e))

------------------------------------------------------------------------
-- Coefficient vectors.

infixl 6 _+ᵥ_ _-ᵥ_
_+ᵥ_ _-ᵥ_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
_+ᵥ_ = zipWith _+_
_-ᵥ_ = zipWith _-_

-- Sum of all blocks: x₀ + ⋯ + x_{k−1} + z.
sum-blocks : ∀ {k h} → Vec (Vec Carrier h) k → Vec Carrier h → Vec Carrier h
sum-blocks []       z = z
sum-blocks (b ∷ bs) z = b +ᵥ sum-blocks bs z

-- Suffix sums, the blocks of the quotient by X^h − 1.
suffix-blocks : ∀ {k h} → Vec (Vec Carrier h) k → Vec Carrier h → Vec (Vec Carrier h) k
suffix-blocks []       z = []
suffix-blocks (b ∷ bs) z = sum-blocks bs z ∷ suffix-blocks bs z

-- Lower coefficients of the monic Φ = Σ_{i≤k} X^{ih} and of X^h − 1.
-- 1 followed by zeros; empty for h = 0 (only h ≥ 1 is used).
unit : ∀ h → Vec Carrier h
unit zero     = []
unit (suc h′) = 1# ∷ M.zeros h′

phi-lower : ∀ k h → Vec Carrier (k ℕ.* h)
phi-lower k h = concat (replicate k (unit h))

cycle-lower : ∀ h → Vec Carrier h
cycle-lower zero     = []
cycle-lower (suc h′) = - 1# ∷ M.zeros h′

module _ (x : Carrier) where

  eval-+ : ∀ {n} (u v : Vec Carrier n) → eval (u +ᵥ v) x ≈ eval u x + eval v x
  eval-+ [] [] = sym (+-identityˡ 0#)
  eval-+ (a ∷ u) (b ∷ v) = trans (+-congˡ (*-congˡ (eval-+ u v)))
    (solve 5 (λ a b x e f → a :+ b :+ x :* (e :+ f) := a :+ x :* e :+ (b :+ x :* f)) refl a b x (eval u x) (eval v x))

  eval-- : ∀ {n} (u v : Vec Carrier n) → eval (u -ᵥ v) x ≈ eval u x - eval v x
  eval-- [] [] = solve 0 (con (+ 0) := con (+ 0) :- con (+ 0)) refl
  eval-- (a ∷ u) (b ∷ v) = trans (+-congˡ (*-congˡ (eval-- u v)))
    (solve 5 (λ a b x e f → a :- b :+ x :* (e :- f) := a :+ x :* e :- (b :+ x :* f)) refl a b x (eval u x) (eval v x))

  private
    assoc : ∀ {a b d} (u : Vec Carrier a) (v : Vec Carrier b) (w : Vec Carrier d) →
      eval ((u ++ v) ++ w) x ≈ eval (u ++ (v ++ w)) x
    assoc [] v w = refl
    assoc (a ∷ u) v w = +-congˡ (*-congˡ (assoc u v w))

    nil : ∀ {n} (u : Vec Carrier n) → eval (u ++ []) x ≈ eval u x
    nil {n} u = trans (eval-append u [] x) (trans (+-congˡ (zeroʳ (x ^ n))) (+-identityʳ _))

  ev : ∀ {n} → Vec Carrier n → Carrier
  ev v = eval v x

  -- eval (x₀ ++ ⋯ ++ x_{k−1} ++ z) = horner (X^h) (eval xᵢ) (eval z)
  eval-blocks : ∀ {k h m} (xs : Vec (Vec Carrier h) k) (z : Vec Carrier m) →
    eval (concat xs ++ z) x ≈ horner (x ^ h) (map ev xs) (ev z)
  eval-blocks [] z = refl
  eval-blocks {h = h} (b ∷ bs) z = trans (assoc b (concat bs) z)
    (trans (eval-append b (concat bs ++ z) x) (+-congˡ (*-congˡ (eval-blocks bs z))))

  eval-concat : ∀ {k h} (xs : Vec (Vec Carrier h) k) → eval (concat xs) x ≈ horner (x ^ h) (map ev xs) 0#
  eval-concat xs = trans (sym (nil (concat xs))) (eval-blocks xs [])

  eval-zeros-tail : ∀ {n} (u : Vec Carrier n) m → eval (u ++ M.zeros m) x ≈ eval u x
  eval-zeros-tail {n} u m = trans (eval-append u (M.zeros m) x)
    (trans (+-congˡ (trans (*-congˡ (eval-zeros m x)) (zeroʳ _))) (+-identityʳ _))

  eval-pad : ∀ {m n} (le : m ℕ.≤ n) (u : Vec Carrier m) → eval (padRight le 0# u) x ≈ eval u x
  eval-pad {n = n} le [] = eval-zeros n x
  eval-pad {n = suc n} (s≤s le) (a ∷ u) = +-congˡ (*-congˡ (eval-pad le u))

  eval-sum-blocks : ∀ {k h} (xs : Vec (Vec Carrier h) k) z → ev (sum-blocks xs z) ≈ total (map ev xs) (ev z)
  eval-sum-blocks [] z = refl
  eval-sum-blocks (b ∷ bs) z = trans (eval-+ b (sum-blocks bs z)) (+-congˡ (eval-sum-blocks bs z))

  eval-suffixes : ∀ {k h} (xs : Vec (Vec Carrier h) k) z →
    horner (x ^ h) (map ev (suffix-blocks xs z)) 0# ≈ suffixes (x ^ h) (map ev xs) (ev z)
  eval-suffixes [] z = refl
  eval-suffixes (b ∷ bs) z = +-cong (eval-sum-blocks bs z) (*-congˡ (eval-suffixes bs z))

  eval-reduced : ∀ {k h} (xs : Vec (Vec Carrier h) k) z →
    horner (x ^ h) (map ev (map (_-ᵥ z) xs)) 0# ≈ reduced (x ^ h) (map ev xs) (ev z)
  eval-reduced [] z = refl
  eval-reduced (b ∷ bs) z = +-cong (eval-- b z) (*-congˡ (eval-reduced bs z))

  private
    unit-1 : ∀ h′ → ev (1# ∷ M.zeros h′) ≈ 1#
    unit-1 h′ = trans (+-congˡ (trans (*-congˡ (eval-zeros h′ x)) (zeroʳ x))) (+-identityʳ 1#)

    eval-unit : ∀ h → .{{NonZero h}} → ev (unit h) ≈ 1#
    eval-unit (suc h′) = unit-1 h′

    ones : ∀ {h} k (u : Vec Carrier h) → ev u ≈ 1# → ∀ {z z′} → z ≈ z′ →
      horner (x ^ h) (map ev (replicate k u)) z ≈ horner (x ^ h) (replicate k 1#) z′
    ones zero u e ez = ez
    ones (suc k) u e ez = +-cong e (*-congˡ (ones k u e ez))

  eval-phi : ∀ k h → .{{NonZero h}} → ev (phi-lower k h ++ (1# ∷ [])) ≈ phi k (x ^ h)
  eval-phi k h = trans (eval-blocks (replicate k (unit h)) (1# ∷ []))
    (ones k _ (eval-unit h) (unit-1 0))

  eval-cycle : ∀ h → .{{NonZero h}} → ev (cycle-lower h ++ (1# ∷ [])) ≈ x ^ h - 1#
  eval-cycle (suc h′) = trans (+-congˡ (*-congˡ (trans (eval-append (M.zeros h′) (1# ∷ []) x)
      (trans (+-cong (eval-zeros h′ x) (*-congˡ (unit-1 0))) (trans (+-identityˡ _) (*-identityʳ _))))))
    (+-comm _ _)

------------------------------------------------------------------------
-- Coefficients from evaluations, and the remainder theorems.

module Domain
  (equal? : Decidable _≈_)
  (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#)
  (points : ∀ n → Σ[ xs ∈ List Carrier ] Roots.Distinct xs × n ℕ.< length xs)
  where

  private
    zero? : ∀ {d} (p : D.Poly d) → Dec (Roots.Zero p)
    zero? (D.con a) = equal? a 0#
    zero? (a D.▹ p) with equal? a 0# | zero? p
    ... | yes a0 | yes p0 = yes (a0 , p0)
    ... | no na  | _      = no (λ (a0 , _) → na a0)
    ... | yes _  | no np  = no (λ (_ , p0) → np p0)

    from-zero : ∀ {m} (u v : Vec Carrier (suc m)) → Roots.Zero (D.fromVec (u -ᵥ v)) → M._≋_ u v
    from-zero (a ∷ []) (b ∷ []) z = D.subtract-zero a b z ∷ []
    from-zero (a ∷ a′ ∷ u) (b ∷ b′ ∷ v) (z , zs) = D.subtract-zero a b z ∷ from-zero (a′ ∷ u) (b′ ∷ v) zs

  -- Vectors with equal evaluations everywhere are equal coefficientwise.
  coefficients : ∀ {n} (u v : Vec Carrier n) → (∀ x → eval u x ≈ eval v x) → M._≋_ u v
  coefficients [] [] _ = []
  coefficients {suc m} u v e with zero? (D.fromVec (u -ᵥ v))
  ... | yes z = from-zero u v z
  ... | no nz with points m
  ...   | xs , distinct , many = ⊥-elim (ℕP.<⇒≱ many
          (Roots.IntegralDomain.roots-bound no-zero-divisors (D.fromVec d) nz xs distinct
            (All.tabulate (λ {x} _ → root x))))
    where
    d = u -ᵥ v
    root : ∀ x → D.eval (D.fromVec d) x ≈ 0#
    root x = trans (sym (D.eval-toVec (D.fromVec d) x))
      (trans (reflexive (Eq.cong (λ w → eval w x) (D.to-from d)))
      (trans (eval-- x u v) (D.subtract-equal _ _ (e x))))

  -- The remainder is any r with q·f + r = w for some q.
  remainder-of : ∀ {p n} (g : Vec Carrier p) (w : Vec Carrier n) (q : Vec Carrier n) (r : Vec Carrier p) →
    (∀ x → eval q x * eval (g ++ (1# ∷ [])) x + eval r x ≈ eval w x) → M._≋_ (M.remainder g w) r
  remainder-of {p} g w q r e = proj₂ (M.unique g (M.quotient g w) q (M.remainder g w) r
    (M.≋-trans (M.reconstruct g w) (M.≋-sym (coefficients _ _ λ x →
      trans (ME.compose-eval g q r x) (trans (e x) (sym (eval-zeros-tail x w p)))))))

  -- w mod Φ, Φ = Σ_{i≤k} X^{ih}: blocks xᵢ − z.
  phi-remainder : ∀ {k h} .{{_ : NonZero h}} (xs : Vec (Vec Carrier h) k) (z : Vec Carrier h) →
    M._≋_ (M.remainder (phi-lower k h) (concat xs ++ z)) (concat (map (_-ᵥ z) xs))
  phi-remainder {k} {h} xs z = remainder-of (phi-lower k h) (concat xs ++ z)
    (padRight (ℕP.m≤n+m h (k ℕ.* h)) 0# z) (concat (map (_-ᵥ z) xs)) λ x →
    let t = x ^ h; vs = map (ev x) xs; Z = ev x z in begin
    eval (padRight _ 0# z) x * ev x (phi-lower k h ++ (1# ∷ [])) + eval (concat (map (_-ᵥ z) xs)) x
      ≈⟨ +-cong (*-cong (eval-pad x (ℕP.m≤n+m h (k ℕ.* h)) z) (eval-phi x k h)) (trans (eval-concat x (map (_-ᵥ z) xs)) (eval-reduced x xs z)) ⟩
    Z * phi k t + reduced t vs Z   ≈⟨ trans (+-comm _ _) (sym (phi-identity t vs Z)) ⟩
    horner t vs Z                  ≈⟨ sym (eval-blocks x xs z) ⟩
    eval (concat xs ++ z) x        ∎

  -- w mod (X^h − 1): the sum of the blocks.
  cycle-remainder : ∀ {k h} .{{_ : NonZero h}} (xs : Vec (Vec Carrier h) k) (z : Vec Carrier h) →
    M._≋_ (M.remainder (cycle-lower h) (concat xs ++ z)) (sum-blocks xs z)
  cycle-remainder {k} {h} xs z = remainder-of (cycle-lower h) (concat xs ++ z)
    (concat (suffix-blocks xs z) ++ M.zeros h) (sum-blocks xs z) λ x →
    let t = x ^ h; vs = map (ev x) xs; Z = ev x z in begin
    eval (concat (suffix-blocks xs z) ++ M.zeros h) x * ev x (cycle-lower h ++ (1# ∷ [])) + ev x (sum-blocks xs z)
      ≈⟨ +-cong (*-cong (trans (eval-zeros-tail x (concat (suffix-blocks xs z)) h) (trans (eval-concat x (suffix-blocks xs z)) (eval-suffixes x xs z))) (eval-cycle x h))
                (eval-sum-blocks x xs z) ⟩
    suffixes t vs Z * (t - 1#) + total vs Z  ≈⟨ sym (cycle-identity t vs Z) ⟩
    horner t vs Z                            ≈⟨ sym (eval-blocks x xs z) ⟩
    eval (concat xs ++ z) x                  ∎

  ----------------------------------------------------------------------
  -- Remainder composition.

  -- Any quotient length: q·f + r = w with q of length m.
  remainder-of-any : ∀ {p n m} (g : Vec Carrier p) (w : Vec Carrier n) (q : Vec Carrier m) (r : Vec Carrier p) →
    (∀ x → eval q x * eval (g ++ (1# ∷ [])) x + eval r x ≈ eval w x) → M._≋_ (M.remainder g w) r
  remainder-of-any {p} {n} {m} g w q r e = M.≋-trans (M.≋-sym padded) direct
    where
    w′ = w ++ M.zeros m
    direct : M._≋_ (M.remainder g w′) r
    direct = remainder-of g w′ (padRight (ℕP.m≤n+m m n) 0# q) r λ x →
      trans (+-congʳ (*-congʳ (eval-pad x (ℕP.m≤n+m m n) q))) (trans (e x) (sym (eval-zeros-tail x w m)))
    padded : M._≋_ (M.remainder g w′) (M.remainder g w)
    padded = remainder-of g w′ (padRight (ℕP.m≤m+n n m) 0# (M.quotient g w)) (M.remainder g w) λ x →
      trans (+-congʳ (*-congʳ (eval-pad x (ℕP.m≤m+n n m) (M.quotient g w))))
        (trans (sym (ME.division-eval g w x)) (sym (eval-zeros-tail x w m)))

  -- Products and sums of coefficient vectors, with their evaluations.
  infixl 7 _⊛_
  _⊛_ : ∀ {m n} → Vec Carrier m → Vec Carrier n → Vec Carrier (n ℕ.+ m)
  _⊛_ {m} {n} a b = tabulate (λ i → convolution a b (toℕ i))

  eval-⊛ : ∀ {m n} (a : Vec Carrier m) (b : Vec Carrier n) x → eval (a ⊛ b) x ≈ eval a x * eval b x
  eval-⊛ {m} {n} a b x = trans (prefix-tabulate (n ℕ.+ m) (convolution a b) x) (convolution-eval a b x)

  infixl 6 _⊞_
  _⊞_ : ∀ {m n} → Vec Carrier m → Vec Carrier n → Vec Carrier (m ℕ.+ n)
  _⊞_ {m} {n} a b = padRight (ℕP.m≤m+n m n) 0# a +ᵥ padRight (ℕP.m≤n+m n m) 0# b

  eval-⊞ : ∀ {m n} (a : Vec Carrier m) (b : Vec Carrier n) x → eval (a ⊞ b) x ≈ eval a x + eval b x
  eval-⊞ {m} {n} a b x = trans (eval-+ x (padRight (ℕP.m≤m+n m n) 0# a) (padRight (ℕP.m≤n+m n m) 0# b)) (+-cong (eval-pad x (ℕP.m≤m+n m n) a) (eval-pad x (ℕP.m≤n+m n m) b))

  -- The monic polynomial g + X^p divides f + X^q, with cofactor c.
  record Divides {p q} (g : Vec Carrier p) (f : Vec Carrier q) : Set (c ⊔ ℓ) where
    field
      {degree} : ℕ
      cofactor : Vec Carrier degree
      factors  : ∀ x → eval (f ++ (1# ∷ [])) x ≈ eval (g ++ (1# ∷ [])) x * eval cofactor x

  divides-refl : ∀ {p} (g : Vec Carrier p) → Divides g g
  divides-refl g = record { cofactor = 1# ∷ [] ; factors = λ x →
    sym (trans (*-congˡ (trans (+-congˡ (zeroʳ x)) (+-identityʳ 1#))) (*-identityʳ _)) }

  divides-trans : ∀ {p q r} {g : Vec Carrier p} {f : Vec Carrier q} {h : Vec Carrier r} →
    Divides g f → Divides f h → Divides g h
  divides-trans d₁ d₂ = record { cofactor = D₁.cofactor ⊛ D₂.cofactor ; factors = λ x →
    trans (D₂.factors x) (trans (*-congʳ (D₁.factors x))
      (trans (*-assoc _ _ _) (*-congˡ (sym (eval-⊛ D₁.cofactor D₂.cofactor x))))) }
    where module D₁ = Divides d₁; module D₂ = Divides d₂

  -- If g divides f then w mod f mod g = w mod g.
  remainder-compose : ∀ {p q n} (g : Vec Carrier p) (f : Vec Carrier q) → Divides g f → (w : Vec Carrier n) →
    M._≋_ (M.remainder g (M.remainder f w)) (M.remainder g w)
  remainder-compose g f d w = M.≋-sym (remainder-of-any g w ((Qf ⊛ C) ⊞ Qg) Rg λ x → begin
      eval ((Qf ⊛ C) ⊞ Qg) x * G x + eval Rg x
        ≈⟨ +-congʳ (*-congʳ (trans (eval-⊞ (Qf ⊛ C) Qg x) (+-congʳ (eval-⊛ Qf C x)))) ⟩
      (eval Qf x * eval C x + eval Qg x) * G x + eval Rg x
        ≈⟨ solve 5 (λ a c b g r → (a :* c :+ b) :* g :+ r := a :* (g :* c) :+ (b :* g :+ r)) refl
             (eval Qf x) (eval C x) (eval Qg x) (G x) (eval Rg x) ⟩
      eval Qf x * (G x * eval C x) + (eval Qg x * G x + eval Rg x)
        ≈⟨ +-cong (*-congˡ (sym (Divides.factors d x))) (sym (ME.division-eval g Rf x)) ⟩
      eval Qf x * eval (f ++ (1# ∷ [])) x + eval Rf x
        ≈⟨ sym (ME.division-eval f w x) ⟩
      eval w x ∎)
    where
    C = Divides.cofactor d
    Qf = M.quotient f w; Rf = M.remainder f w
    Qg = M.quotient g Rf; Rg = M.remainder g Rf
    G = λ x → eval (g ++ (1# ∷ [])) x

  ----------------------------------------------------------------------
  -- Divisibilities among X^((k+1)h) − 1, X^h − 1 and Φ = Σ_{i≤k} X^{ih}.

  private
    -- (1 + t + ⋯ + t^k)(t − 1) = t^(k+1) − 1
    geometric : ∀ k t → phi k t * (t - 1#) ≈ t ^ suc k - 1#
    geometric zero t = solve 1 (λ t → con (+ 1) :* (t :- con (+ 1)) := t :* con (+ 1) :- con (+ 1)) refl t
    geometric (suc k) t = trans
      (solve 3 (λ t P Q → (con (+ 1) :+ t :* P) :* (t :- con (+ 1)) := (t :- con (+ 1)) :+ t :* (P :* (t :- con (+ 1)))) refl t (phi k t) (t ^ suc k))
      (trans (+-congˡ (*-congˡ (geometric k t)))
        (solve 2 (λ t Q → (t :- con (+ 1)) :+ t :* (Q :- con (+ 1)) := t :* Q :- con (+ 1)) refl t (t ^ suc k)))

    power : ∀ k h x → x ^ (k ℕ.* h ℕ.+ h) ≈ (x ^ h) ^ suc k
    power k h x = trans (^-homo-* x (k ℕ.* h) h) (trans (*-comm _ _) (*-congˡ (trans
      (reflexive (Eq.cong (x ^_) (ℕP.*-comm k h))) (sym (^-assocʳ x h k)))))

    nonZero-sum : ∀ k h → .{{NonZero h}} → NonZero (k ℕ.* h ℕ.+ h)
    nonZero-sum k h = ℕ.>-nonZero (ℕP.<-≤-trans (ℕ.>-nonZero⁻¹ h) (ℕP.m≤n+m h (k ℕ.* h)))

  -- X^((k+1)h) − 1 = Φ · (X^h − 1)
  phi-divides : ∀ k h .{{_ : NonZero h}} → Divides (phi-lower k h) (cycle-lower (k ℕ.* h ℕ.+ h))
  phi-divides k h = record { cofactor = cycle-lower h ++ (1# ∷ []) ; factors = λ x →
    trans (eval-cycle x (k ℕ.* h ℕ.+ h) {{nonZero-sum k h}}) (trans (+-congʳ (power k h x))
      (trans (sym (geometric k (x ^ h))) (sym (*-cong (eval-phi x k h) (eval-cycle x h))))) }

  -- X^((k+1)h) − 1 = (X^h − 1) · Φ
  cycle-divides : ∀ k h .{{_ : NonZero h}} → Divides (cycle-lower h) (cycle-lower (k ℕ.* h ℕ.+ h))
  cycle-divides k h = record { cofactor = phi-lower k h ++ (1# ∷ []) ; factors = λ x →
    trans (Divides.factors (phi-divides k h) x) (*-comm _ _) }
