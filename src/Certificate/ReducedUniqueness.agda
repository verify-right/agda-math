{-# OPTIONS --safe --without-K #-}
-- A reduced polynomial that vanishes on 𝔽_qᵏ has zero coefficients.
--
-- Let H be a term list over the field 𝔽_q (carrier Fin q) whose exponents
-- are all < q (`FieldEquations.Field.Reduced`). If H(x) = 0 for every
-- x ∈ 𝔽_qᵏ then coeffS H γ = 0 for every γ (`vanishing⇒zero`).
-- Proof by induction on k. Split H by the exponent i of the first variable:
-- H(x, xs) = Σ_{i<q} xⁱ·Hᵢ(xs) (`eval-tails`) and coeffS H (i ∷ δ) =
-- coeffS Hᵢ δ (`coeff-tails`). For fixed xs, the univariate polynomial
-- with coefficients Hᵢ(xs) has fewer than q + 1 coefficients and vanishes at
-- all q elements of 𝔽_q, so it is zero (`Algebra.Polynomial.Roots.Domain.
-- zero-of-roots`). Hence every Hᵢ vanishes on 𝔽_qᵏ⁻¹, and the induction
-- hypothesis applies. Exponents i ≥ q have no terms.
-- Consequently reduced representatives of functions 𝔽_qᵏ → 𝔽_q are unique.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed.,
--   Cambridge University Press, 1997, Chapter 7, §1; N. Alon,
--   Combinatorial Nullstellensatz, Combin. Probab. Comput. 8 (1999),
--   Lemma 2.1. Related: `Algebra.SchwartzZippel.Grid.nonvanishing` (nested
--   coefficient vectors).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Certificate.ReducedUniqueness {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc; _<_)
import Data.Nat.Properties as ℕP
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_; toℕ-fromℕ<; toℕ<n)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All as VAll using () renaming ([] to v[]; _∷_ to _v∷_)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.List.Relation.Unary.All as LAll using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as P
open import Certificate.Macaulay isField using (Ring; Exp; mono; SPoly; evalS)
open import Certificate.FieldEquations isField using (coeffS; _≟ᵉ_; [_≟_]_; module Field)
open Field q using (Reduced)
open CommutativeRing Ring using (_+_; _*_; 0#; 1#; zeroˡ; zeroʳ; +-identityʳ; +-identityˡ; *-identityˡ; *-identityʳ; *-assoc; *-comm)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using (sum; sum-cong-≋; ∑-distrib-+) renaming (sum-replicate-zero to zeros)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (*-distribˡ-sum)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; con)
open import Data.Integer.Base using (+_)
import Algebra.Polynomial.Base isField as B
open import Algebra.Polynomial.Roots isField _≟_ using (module Domain)
open P.≡-Reasoning

private
  integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 (begin
    a                ≡⟨ sym (*-identityʳ a) ⟩
    a * 1#           ≡⟨ cong (a *_) (sym (proj₂ (inverse b b≢0))) ⟩
    a * (b * b′)     ≡⟨ sym (*-assoc a b b′) ⟩
    (a * b) * b′     ≡⟨ cong (_* b′) ab≡0 ⟩
    0# * b′          ≡⟨ zeroˡ b′ ⟩
    0#               ∎)
    where b′ = proj₁ (inverse b b≢0)

  open Domain 1≢0 integral using (zero-of-roots)

  if-mul : ∀ (b : Bool) u v → (if b then u else 0#) * v ≡ (if b then u * v else 0#)
  if-mul true u v = refl
  if-mul false u v = zeroˡ v

  if-and : ∀ (b b′ : Bool) c → (if b ∧ b′ then c else 0#) ≡ (if b then (if b′ then c else 0#) else 0#)
  if-and true b′ c = refl
  if-and false b′ c = refl

------------------------------------------------------------------------
-- Splitting by the first exponent

tails : ∀ {k} → SPoly (suc k) → ℕ → SPoly k
tails [] i = []
tails ((c , e ∷ δ) ∷ p) i = if does (e ℕP.≟ i) then (c , δ) ∷ tails p i else tails p i

coeff-tails : ∀ {k} (p : SPoly (suc k)) i δ → coeffS p (i ∷ δ) ≡ coeffS (tails p i) δ
coeff-tails [] i δ = refl
coeff-tails ((c , e ∷ δ′) ∷ p) i δ = trans (cong₂ _+_ (if-and (does (e ℕP.≟ i)) (does (δ′ ≟ᵉ δ)) c) (coeff-tails p i δ)) (go (does (e ℕP.≟ i)))
  where
  go : ∀ b → (if b then [ δ′ ≟ δ ] c else 0#) + coeffS (tails p i) δ ≡ coeffS (if b then (c , δ′) ∷ tails p i else tails p i) δ
  go true = refl
  go false = +-identityˡ _

-- One term c·x^e·x^δ with e < q, split over i < q.
private
  sum-single : ∀ {n} (e : ℕ) (lt : e < n) (g : Fin n → Fin q) (t : Fin q) →
    (∀ i → g i ≡ (if does (e ℕP.≟ F.toℕ i) then t else 0#)) → sum g ≡ t
  sum-single {suc n} zero lt g t h = trans (cong₂ _+_ (h F.zero) (trans (sum-cong-≋ {n} λ i → h (F.suc i)) (zeros n))) (+-identityʳ t)
  sum-single {suc n} (suc e) (ℕ.s≤s lt) g t h = trans (cong₂ _+_ (h F.zero) (sum-single e lt (λ i → g (F.suc i)) t (λ i → h (F.suc i)))) (+-identityˡ t)

eval-tails : ∀ {k} (p : SPoly (suc k)) → Reduced p → ∀ x xs →
  evalS p (x ∷ xs) ≡ sum (λ (i : Fin q) → x ^ F.toℕ i * evalS (tails p (F.toℕ i)) xs)
eval-tails [] [] x xs = sym (trans (sum-cong-≋ {q} (λ i → zeroʳ _)) (zeros q))
eval-tails ((c , e ∷ δ) ∷ p) ((e<q v∷ _) ∷ red) x xs = begin
  c * (x ^ e * mono δ xs) + evalS p (x ∷ xs)
    ≡⟨ cong₂ _+_ (sym (sum-single e e<q G (c * (x ^ e * mono δ xs)) (λ i → term i (e ℕP.≟ F.toℕ i)))) (eval-tails p red x xs) ⟩
  sum {q} (λ i → if does (e ℕP.≟ F.toℕ i) then x ^ F.toℕ i * (c * mono δ xs) else 0#) + sum {q} (λ i → x ^ F.toℕ i * evalS (tails p (F.toℕ i)) xs)
    ≡⟨ sym (∑-distrib-+ {q} G (λ i → x ^ F.toℕ i * evalS (tails p (F.toℕ i)) xs)) ⟩
  sum {q} (λ i → (if does (e ℕP.≟ F.toℕ i) then x ^ F.toℕ i * (c * mono δ xs) else 0#) + x ^ F.toℕ i * evalS (tails p (F.toℕ i)) xs)
    ≡⟨ sum-cong-≋ {q} (λ i → split i (does (e ℕP.≟ F.toℕ i))) ⟩
  sum {q} (λ i → x ^ F.toℕ i * evalS (tails ((c , e ∷ δ) ∷ p) (F.toℕ i)) xs) ∎
  where
  G : Fin q → Fin q
  G i = if does (e ℕP.≟ F.toℕ i) then x ^ F.toℕ i * (c * mono δ xs) else 0#
  term : ∀ i (d : Dec (e ≡ F.toℕ i)) → (if does d then x ^ F.toℕ i * (c * mono δ xs) else 0#) ≡ (if does d then c * (x ^ e * mono δ xs) else 0#)
  term i (yes refl) = solve 3 (λ y c m → y :* (c :* m) := c :* (y :* m)) refl (x ^ e) c (mono δ xs)
  term i (no _) = refl
  split : ∀ i b → (if b then x ^ F.toℕ i * (c * mono δ xs) else 0#) + x ^ F.toℕ i * evalS (tails p (F.toℕ i)) xs
                  ≡ x ^ F.toℕ i * evalS (if b then (c , δ) ∷ tails p (F.toℕ i) else tails p (F.toℕ i)) xs
  split i true = solve 4 (λ y c m t → y :* (c :* m) :+ y :* t := y :* (c :* m :+ t)) refl (x ^ F.toℕ i) c (mono δ xs) (evalS (tails p (F.toℕ i)) xs)
  split i false = +-identityˡ _

------------------------------------------------------------------------
-- The induction

private
  horner : ∀ n (L : Fin n → Fin q) x → B.eval (List.tabulate L) x ≡ sum {n} (λ i → x ^ F.toℕ i * L i)
  horner zero L x = refl
  horner (suc n) L x = cong₂ _+_ (sym (*-identityˡ (L F.zero)))
    (trans (cong (x *_) (horner n (λ i → L (F.suc i)) x))
      (trans (*-distribˡ-sum x (λ i → x ^ F.toℕ i * L (F.suc i)))
        (sum-cong-≋ {n} (λ i → sym (*-assoc x (x ^ F.toℕ i) (L (F.suc i)))))))

  coeff-tabulate : ∀ {n} (L : Fin n → Fin q) i → B.coeff (List.tabulate L) (F.toℕ i) ≡ L i
  coeff-tabulate L F.zero = refl
  coeff-tabulate L (F.suc i) = coeff-tabulate (λ j → L (F.suc j)) i

  tails-reduced : ∀ {k} (p : SPoly (suc k)) i → Reduced p → Reduced (tails p i)
  tails-reduced [] i [] = []
  tails-reduced ((c , e ∷ δ) ∷ p) i ((_ v∷ rδ) ∷ red) with does (e ℕP.≟ i)
  ... | true = rδ ∷ tails-reduced p i red
  ... | false = tails-reduced p i red

  tails-high : ∀ {k} (p : SPoly (suc k)) i → Reduced p → ¬ (i < q) → tails p i ≡ []
  tails-high [] i [] ge = refl
  tails-high ((c , e ∷ δ) ∷ p) i ((e<q v∷ _) ∷ red) ge = go (e ℕP.≟ i)
    where
    go : (d : Dec (e ≡ i)) → (if does d then (c , δ) ∷ tails p i else tails p i) ≡ []
    go (yes refl) = ⊥-elim (ge e<q)
    go (no _) = tails-high p i red ge

  coeff-nil : (H : SPoly 0) → coeffS H [] ≡ evalS H []
  coeff-nil [] = refl
  coeff-nil ((c , []) ∷ p) = cong₂ _+_ (sym (*-identityʳ c)) (coeff-nil p)

-- A reduced term list vanishing on 𝔽_qᵏ has zero coefficients.
vanishing⇒zero : ∀ {k} (H : SPoly k) → Reduced H → (∀ x → evalS H x ≡ 0#) → ∀ γ → coeffS H γ ≡ 0#
vanishing⇒zero {zero} H red z [] = trans (coeff-nil H) (z [])
vanishing⇒zero {suc k} H red z (e ∷ δ) = trans (coeff-tails H e δ) (high-or-low (e ℕP.<? q))
  where
  -- For fixed xs the coefficients Hᵢ(xs) form a polynomial with q roots.
  slice-zero : ∀ i xs → evalS (tails H (F.toℕ i)) xs ≡ 0#
  slice-zero i xs = trans (sym (coeff-tabulate L i)) (B.at Zf (F.toℕ i))
    where
    L : Fin q → Fin q
    L j = evalS (tails H (F.toℕ j)) xs
    roots : All (λ a → B.eval (List.tabulate L) a ≡ 0#) (List.allFin q)
    roots = Data.List.Relation.Unary.All.Properties.tabulate⁺ (λ a → trans (horner q L a) (trans (sym (eval-tails H red a xs)) (z (a ∷ xs))))
      where import Data.List.Relation.Unary.All.Properties
    Zf = zero-of-roots (List.tabulate L) (List.allFin q)
      (ℕP.≤-reflexive (trans (Data.List.Properties.length-tabulate L) (sym (Data.List.Properties.length-tabulate (λ (j : Fin q) → j)))))
      (Data.List.Relation.Unary.AllPairs.Properties.tabulate⁺ (λ ne → ne)) roots
      where
      import Data.List.Properties
      import Data.List.Relation.Unary.AllPairs.Properties

  high-or-low : Dec (e < q) → coeffS (tails H e) δ ≡ 0#
  high-or-low (yes lt) = subst (λ i → coeffS (tails H i) δ ≡ 0#) (toℕ-fromℕ< lt)
    (vanishing⇒zero (tails H (F.toℕ (F.fromℕ< lt))) (tails-reduced H _ red) (slice-zero (F.fromℕ< lt)) δ)
  high-or-low (no ge) = cong (λ p → coeffS p δ) (tails-high H e red ge)
