{-# OPTIONS --safe --without-K #-}
-- ℤ/N for every modulus N > 0, as the ring ℤ with the congruence
-- a ≈ b ⇔ N ∣ a − b (`ring`). The carrier and operations are those of ℤ,
-- so the identity map is a ring homomorphism ℤ → ℤ/N (`reduce`); any
-- equation over ℤ holds mod N, and any matrix identity over ℤ (such as an
-- invertibility certificate) holds over ℤ/N.
-- Each class has the representative x mod N < N (`encode`, `decode`),
-- unique by `canonical`: if N ∣ r − r′ with r, r′ < N then r = r′.
-- Related: agda-number-theory 616ead0, src/Modular/Ring.agda (ℤ/pℤ on ℕ
--   representatives); `Ring.FiniteTable.modular` (tables for concrete N);
--   Mathlib `ZMod`, `Int.emod_emod_of_dvd`, `Int.ModEq`.
open import Data.Nat.Base as ℕ using (ℕ; NonZero)
module Integer.Modular (N : ℕ) .{{_ : NonZero N}} where

open import Level using (0ℓ)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_; _-_; ∣_∣; _%ℕ_; _/ℕ_)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Divisibility.Signed
  using (_∣_; divides; ∣m∣n⇒∣m+n; ∣m⇒∣-m; ∣m⇒∣m*n; ∣n⇒∣m*n; ∣⇒∣ᵤ; ∣-reflexive)
import Data.Nat.Divisibility as ℕD
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (m<n⇒m%n≡m)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (fromℕ<-toℕ; toℕ-fromℕ<)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Empty using (⊥; ⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)

infix 4 _≈_
record _≈_ (a b : ℤ) : Set where
  constructor mod
  field divisible : + N ∣ a - b
open _≈_ public

private
  lift : ∀ {a b} → a ≡ b → a ≈ b
  lift {a} P.refl = mod (divides (+ 0) (ZP.+-inverseʳ a))

  -- a − b written in two ways, for transporting divisibility.
  via : ∀ {a b} {x} → x ≡ a - b → + N ∣ x → a ≈ b
  via P.refl d = mod d

≈-refl : ∀ {a} → a ≈ a
≈-refl = lift P.refl

≈-sym : ∀ {a b} → a ≈ b → b ≈ a
≈-sym {a} {b} (mod d) = via (lemma a b) (∣m⇒∣-m d)
  where lemma : ∀ a b → - (a - b) ≡ b - a
        lemma = solve-∀

≈-trans : ∀ {a b c} → a ≈ b → b ≈ c → a ≈ c
≈-trans {a} {b} {c} (mod d) (mod e) = via (lemma a b c) (∣m∣n⇒∣m+n d e)
  where lemma : ∀ a b c → (a - b) + (b - c) ≡ a - c
        lemma = solve-∀

+-cong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → a + b ≈ a′ + b′
+-cong {a} {a′} {b} {b′} (mod d) (mod e) = via (lemma a a′ b b′) (∣m∣n⇒∣m+n d e)
  where lemma : ∀ a a′ b b′ → (a - a′) + (b - b′) ≡ (a + b) - (a′ + b′)
        lemma = solve-∀

*-cong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → a * b ≈ a′ * b′
*-cong {a} {a′} {b} {b′} (mod d) (mod e) = via (lemma a a′ b b′) (∣m∣n⇒∣m+n (∣n⇒∣m*n a e) (∣m⇒∣m*n b′ d))
  where lemma : ∀ a a′ b b′ → a * (b - b′) + (a - a′) * b′ ≡ a * b - a′ * b′
        lemma = solve-∀

-‿cong : ∀ {a a′} → a ≈ a′ → - a ≈ - a′
-‿cong {a} {a′} (mod d) = via (lemma a a′) (∣m⇒∣-m d)
  where lemma : ∀ a a′ → - (a - a′) ≡ - a - - a′
        lemma = solve-∀

isCommutativeRing : IsCommutativeRing _≈_ _+_ _*_ -_ (+ 0) (+ 1)
isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans }
              ; ∙-cong = +-cong }
            ; assoc = λ a b c → lift (ZP.+-assoc a b c) }
          ; identity = (λ a → lift (ZP.+-identityˡ a)) , (λ a → lift (ZP.+-identityʳ a)) }
        ; inverse = (λ a → lift (ZP.+-inverseˡ a)) , (λ a → lift (ZP.+-inverseʳ a))
        ; ⁻¹-cong = -‿cong }
      ; comm = λ a b → lift (ZP.+-comm a b) }
    ; *-cong = *-cong
    ; *-assoc = λ a b c → lift (ZP.*-assoc a b c)
    ; *-identity = (λ a → lift (ZP.*-identityˡ a)) , (λ a → lift (ZP.*-identityʳ a))
    ; distrib = (λ a b c → lift (ZP.*-distribˡ-+ a b c)) , (λ a b c → lift (ZP.*-distribʳ-+ a b c)) }
  ; *-comm = λ a b → lift (ZP.*-comm a b) }
  where open import Data.Product.Base using (_,_)

ring : CommutativeRing 0ℓ 0ℓ
ring = record { isCommutativeRing = isCommutativeRing }

-- The identity is a ring homomorphism ℤ → ℤ/N.
reduce : IsRingHomomorphism (CommutativeRing.rawRing ZP.+-*-commutativeRing) (CommutativeRing.rawRing ring) (λ x → x)
reduce = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = lift } ; homo = λ x y → ≈-refl {x + y} }
        ; ε-homo = ≈-refl {+ 0} }
      ; *-homo = λ x y → ≈-refl {x * y} }
    ; 1#-homo = ≈-refl {+ 1} }
  ; -‿homo = λ x → ≈-refl { - x} }

------------------------------------------------------------------------
-- Representatives

private
  r : ℤ → ℕ
  r x = x %ℕ N

  -- x − r(x) = (x / N)·N.
  quotient : ∀ x → + r x ≈ x
  quotient x = mod (divides (- (x /ℕ N)) (P.trans (P.cong (λ t → + r x - t) (a≡a%ℕn+[a/ℕn]*n x N)) (lemma (+ r x) (x /ℕ N) (+ N))))
    where lemma : ∀ a q n → a - (a + q * n) ≡ - q * n
          lemma = solve-∀

-- Two representatives below N in the same class are equal.
private
  below : ∀ {a b} → a ℕ.< b → b ℕ.< N → + b ≈ + a → ⊥
  below {a} {b} a<b b<N d = ℕD.>⇒∤ {{ℕ.≢-nonZero (λ z → ℕP.<⇒≢ (ℕP.m<n⇒0<n∸m a<b) (P.sym z))}}
    (ℕP.≤-<-trans (ℕP.m∸n≤m b a) b<N) (P.subst (ℕD._∣_ N) dist (∣⇒∣ᵤ (divisible d)))
    where dist : ∣ + b - + a ∣ ≡ b ℕ.∸ a
          dist = P.cong ∣_∣ (P.trans (ZP.m-n≡m⊖n b a) (ZP.⊖-≥ (ℕP.<⇒≤ a<b)))

canonical : ∀ {a b} → a ℕ.< N → b ℕ.< N → + a ≈ + b → a ≡ b
canonical {a} {b} a<N b<N d with ℕP.<-cmp a b
... | tri≈ _ e _ = e
... | tri< a<b _ _ = ⊥-elim (below a<b b<N (≈-sym {+ a} {+ b} d))
... | tri> _ _ b<a = ⊥-elim (below b<a a<N d)

encode : ℤ → Fin N
encode x = fromℕ< (n%ℕd<d x N)

decode : Fin N → ℤ
decode i = + toℕ i

decode-encode : ∀ x → decode (encode x) ≈ x
decode-encode x = P.subst (λ t → + t ≈ x) (P.sym (toℕ-fromℕ< (n%ℕd<d x N))) (quotient x)

encode-cong : ∀ {x y} → x ≈ y → encode x ≡ encode y
encode-cong {x} {y} d = Data.Fin.Properties.toℕ-injective (P.trans (toℕ-fromℕ< _) (P.trans
  (canonical (n%ℕd<d x N) (n%ℕd<d y N) (≈-trans {+ r x} {x} (quotient x) (≈-trans {x} {y} d (≈-sym {+ r y} {y} (quotient y)))))
  (P.sym (toℕ-fromℕ< _))))
  where import Data.Fin.Properties

encode-decode : ∀ i → encode (decode i) ≡ i
encode-decode i = Data.Fin.Properties.toℕ-injective (P.trans (toℕ-fromℕ< _)
  (canonical (n%ℕd<d (decode i) N) (Data.Fin.Properties.toℕ<n i) (quotient (decode i))))
  where import Data.Fin.Properties
