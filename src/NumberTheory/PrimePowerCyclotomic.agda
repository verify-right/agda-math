{-# OPTIONS --safe --without-K #-}
-- The recursive prime-power CRT map computes cyclotomic remainders.
--
-- For w ∈ ℤ[X] of degree < p^e (p = k + 1), `residues e w` lists the monic
-- remainders of w itself modulo Φ_{p^e}, Φ_{p^(e−1)}, …, Φ_p and X − 1,
-- each Φ_{p^j} = Σ_{i≤k} X^{i p^(j−1)} given by `PrimePowerRemainders.phi-lower`.
-- `crt-residues`: `PrimePowerCRT.level e` (the block recursion of
-- Mahatab–Sampath, arXiv:1401.7696v3, Lemma 2.5) equals `residues e`.
-- Proof by induction on e: the top block is `phi-remainder`; the lower part
-- is level e applied to w mod (X^{p^e} − 1) (`cycle-remainder`), and
-- `remainder-compose` removes that intermediate reduction because every
-- Φ_{p^j}, j ≤ e, and X − 1 divide X^{p^e} − 1 (`phi-divides`,
-- `cycle-divides`, `divides-trans`).
-- `decode-residues`: the certified decoder, restated for actual cyclotomic
-- residues: an integer polynomial with the given residues, or a proof that
-- none exists.
open import Data.Nat.Base using (ℕ)
module NumberTheory.PrimePowerCyclotomic (k : ℕ) where

open import Data.Nat.Base as ℕ using (zero; suc; NonZero; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.List.Base as List using (upTo)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺; upTo⁺)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; concat; map; zipWith; replicate; group)
import Data.Vec.Properties as VP
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable using (map′)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; cong; cong₂; sym; trans)
import Polynomial.Monic ℤP.+-*-commutativeRing as M
open import NumberTheory.PrimePowerRemainders ℤP.+-*-commutativeRing as PR
  using (phi-lower; cycle-lower; sum-blocks; _-ᵥ_)
open import NumberTheory.PrimePowerCRTDecoder k public

-- ℤ: decidable equality, no zero divisors, distinct points 0, 1, …, n.
open PR.Domain ℤP._≟_ (λ a b → ℤP.i*j≡0⇒i≡0∨j≡0 a) (λ n →
  List.map +_ (upTo (suc n)) , map⁺ ℤP.+-injective (upTo⁺ (suc n)) ,
  ≡.subst (n ℕ.<_) (sym (trans (LP.length-map +_ (upTo (suc n))) (LP.length-upTo (suc n)))) (ℕP.n<1+n n))
  public

private
  ≋⇒≡ : ∀ {n} {u v : Vec ℤ n} → M._≋_ u v → u ≡ v
  ≋⇒≡ = PW.Pointwise-≡⇒≡

  N-positive : ∀ e → 0 ℕ.< N e
  N-positive zero = s≤s z≤n
  N-positive (suc e) = ℕP.<-≤-trans (N-positive e) (ℕP.m≤n+m (N e) (k ℕ.* N e))

  N-nonZero : ∀ e → NonZero (N e)
  N-nonZero e = ℕ.>-nonZero (N-positive e)

-- Remainders of w modulo Φ_{p^e}, …, Φ_p (in blocks) and X − 1.
residues : ∀ e {n} → Vec ℤ n → Res e
residues zero w = M.remainder (cycle-lower 1) w
residues (suc e) w = proj₁ (group k (N e) (M.remainder (phi-lower k (N e)) w)) , residues e w

-- Reducing first modulo a multiple of X^{p^e} − 1 changes no residue.
residues-compose : ∀ e {q n} (c : Vec ℤ q) → Divides (cycle-lower (N e)) c → (w : Vec ℤ n) →
  residues e (M.remainder c w) ≡ residues e w
residues-compose zero c d w = ≋⇒≡ (remainder-compose (cycle-lower 1) c d w)
residues-compose (suc e) c d w = cong₂ _,_
  (cong (λ v → proj₁ (group k (N e) v))
    (≋⇒≡ (remainder-compose (phi-lower k (N e)) c (divides-trans (phi-divides k (N e) {{N-nonZero e}}) d) w)))
  (residues-compose e c (divides-trans (cycle-divides k (N e) {{N-nonZero e}}) d) w)

private
  group-concat : ∀ {h} (ys : Vec (Vec ℤ h) k) → proj₁ (group k h (concat ys)) ≡ ys
  group-concat {h} ys = sym (concat-injective ys _ (proj₂ (group k h (concat ys))))

  sub-bridge : ∀ {n} (x z : Vec ℤ n) → x ⊕ ⊖ z ≡ x -ᵥ z
  sub-bridge [] [] = refl
  sub-bridge (a ∷ x) (b ∷ z) = cong (_ ∷_) (sub-bridge x z)

  ⊕-identityˡ : ∀ {n} (z : Vec ℤ n) → replicate n (+ 0) ⊕ z ≡ z
  ⊕-identityˡ [] = refl
  ⊕-identityˡ (a ∷ z) = cong₂ _∷_ (ℤP.+-identityˡ a) (⊕-identityˡ z)

  ⊕-assoc : ∀ {n} (x y z : Vec ℤ n) → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
  ⊕-assoc [] [] [] = refl
  ⊕-assoc (a ∷ x) (b ∷ y) (c ∷ z) = cong₂ _∷_ (ℤP.+-assoc a b c) (⊕-assoc x y z)

  sum-bridge : ∀ e {m} (xs : Vec (Vec ℤ (N e)) m) z → sum e xs ⊕ z ≡ sum-blocks xs z
  sum-bridge e [] z = ⊕-identityˡ z
  sum-bridge e (x ∷ xs) z = trans (⊕-assoc x (sum e xs) z) (cong (x ⊕_) (sum-bridge e xs z))

-- The block recursion computes the cyclotomic remainders.
crt-residues : ∀ e (w : Vec ℤ (N e)) → crt e w ≡ residues e w
crt-residues zero (a ∷ []) = cong (_∷ []) (sym (ℤP.+-identityʳ a))
crt-residues (suc e) w = cong₂ _,_ top bottom
  where
  xs = proj₁ (unflatten w); z = proj₂ (unflatten w)
  w≡ : w ≡ concat xs ++ z
  w≡ = sym (flatten-unflatten w)
  top : map (λ x → x ⊕ ⊖ z) xs ≡ proj₁ (group k (N e) (M.remainder (phi-lower k (N e)) w))
  top = sym (trans (cong (λ v → proj₁ (group k (N e) (M.remainder (phi-lower k (N e)) v))) w≡)
    (trans (cong (λ v → proj₁ (group k (N e) v)) (≋⇒≡ (phi-remainder {{N-nonZero e}} xs z)))
    (trans (group-concat (map (_-ᵥ z) xs)) (sym (VP.map-cong (λ x → sub-bridge x z) xs)))))
  bottom : crt e (sum e xs ⊕ z) ≡ residues e w
  bottom = trans (cong (crt e) (trans (sum-bridge e xs z)
      (sym (trans (cong (M.remainder (cycle-lower (N e))) w≡) (≋⇒≡ (cycle-remainder {{N-nonZero e}} xs z))))))
    (trans (crt-residues e (M.remainder (cycle-lower (N e)) w))
      (residues-compose e (cycle-lower (N e)) (divides-refl (cycle-lower (N e))) w))

-- Sound and complete reconstruction from cyclotomic residues.
decode-residues : ∀ e (y : Res e) → Dec (Σ[ w ∈ Vec ℤ (N e) ] residues e w ≡ y)
decode-residues e y = map′
  (λ (w , eq) → w , trans (sym (crt-residues e w)) eq)
  (λ (w , eq) → w , trans (crt-residues e w) eq)
  (decode e y)
