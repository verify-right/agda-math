{-# OPTIONS --safe --without-K #-}
-- The prime-power cyclotomic CRT map and its recursive diagonal form.
--
-- Fix p = k + 1 and an abelian group G of coefficients (ℤ, ℤ/m, …). Inputs
-- at level e are coefficient vectors of length N e = p^e; outputs are
--   Res 0       = G¹,
--   Res (e + 1) = (k blocks of length N e) × Res e.
-- `level (e+1)` splits the input into blocks x₀, …, x_{k−1}, z and applies
-- `Algebra.PrimePowerBlock.Blocks.crt` with A = `level e`:
--   (x, z) ↦ (xᵢ − z, A(Σxᵢ + z)).
-- By `NumberTheory.PrimePowerRemainders`, over a domain these two parts
-- are the remainders modulo Φ_{p^(e+1)} and X^{p^e} − 1; recursively, the
-- output lists the residues modulo Φ_{p^(e+1)}, Φ_{p^e}, …, Φ_p, Φ_1
-- (the last by X − 1). This is the matrix A_{p^(e+1)} of Mahatab–Sampath,
-- arXiv:1401.7696v3, §2.
--
-- `diagonal-step`: after the invertible changes of variables `shift` and
-- `unshift`, level e+1 is id ⊕ p·(level e) (Lemma 2.5). Iterating gives the
-- Smith form diag(1^{φ(p^e)}, p^{φ(p^(e−1))}, …) of Theorem 2.6; the
-- iteration is the recursion of `level`, not a separate matrix statement.
open import Algebra.Bundles using (AbelianGroup)
open import Data.Nat.Base using (ℕ)
module NumberTheory.PrimePowerCRT {a ℓ} (G : AbelianGroup a ℓ) (k : ℕ) where

open import Level using (_⊔_)
open import Function.Base using (id)
open import Data.Nat.Base using (zero; suc; _*_; _+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; concat; zipWith; map; splitAt; group; foldr′)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
import Algebra.Construct.DirectProduct as DP
import Algebra.Properties.AbelianGroup as AGP
import Algebra.Properties.CommutativeSemigroup as CSP
open import Algebra.VecGroup G using (vecGroup)
import Algebra.VecGroup as VG
import Algebra.PrimePowerBlock as PPB

private
  module G = AbelianGroup G
  C = G.Carrier

-- p^e as k·N + N.
N : ℕ → ℕ
N zero    = 1
N (suc e) = k * N e + N e

-- Blocks of length h.
V : ℕ → AbelianGroup a (a ⊔ ℓ)
V = vecGroup

H : ℕ → AbelianGroup a (a ⊔ ℓ)
H zero    = V 1
H (suc e) = DP.abelianGroup (VG.vecGroup (V (N e)) k) (H e)

Res : ℕ → Set a
Res e = AbelianGroup.Carrier (H e)

------------------------------------------------------------------------
-- Blocks of a coefficient vector.

flatten : ∀ {h} → Vec (Vec C h) k × Vec C h → Vec C (k * h + h)
flatten (xs , z) = concat xs ++ z

unflatten : ∀ {h} → Vec C (k * h + h) → Vec (Vec C h) k × Vec C h
unflatten {h} w = proj₁ (group k h (proj₁ (splitAt (k * h) w))) , proj₁ (proj₂ (splitAt (k * h) w))

flatten-unflatten : ∀ {h} (w : Vec C (k * h + h)) → flatten (unflatten w) ≡ w
flatten-unflatten {h} w with splitAt (k * h) w
... | c , z , eq with group k h c
...   | xs , eq′ = ≡.sym (≡.trans eq (≡.cong (_++ z) eq′))

private
  concat-injective : ∀ {n h} (xs ys : Vec (Vec C h) n) → concat xs ≡ concat ys → xs ≡ ys
  concat-injective [] [] _ = ≡.refl
  concat-injective (x ∷ xs) (y ∷ ys) eq =
    let e₁ , e₂ = VP.++-injective x y eq in ≡.cong₂ _∷_ e₁ (concat-injective xs ys e₂)

flatten-injective : ∀ {h} (u v : Vec (Vec C h) k × Vec C h) → flatten u ≡ flatten v → u ≡ v
flatten-injective (xs , z) (ys , w) eq =
  let e₁ , e₂ = VP.++-injective (concat xs) (concat ys) eq
  in ≡.cong₂ _,_ (concat-injective xs ys e₁) e₂

unflatten-flatten : ∀ {h} (u : Vec (Vec C h) k × Vec C h) → unflatten (flatten u) ≡ u
unflatten-flatten u = flatten-injective _ u (flatten-unflatten (flatten u))

private
  _+v_ : ∀ {n} → Vec C n → Vec C n → Vec C n
  _+v_ = zipWith G._∙_

  zipWith-++ : ∀ {m n} (a c : Vec C m) (b d : Vec C n) → (a ++ b) +v (c ++ d) ≡ (a +v c) ++ (b +v d)
  zipWith-++ [] [] b d = ≡.refl
  zipWith-++ (x ∷ a) (y ∷ c) b d = ≡.cong (_ ∷_) (zipWith-++ a c b d)

  concat-+ : ∀ {n h} (xs ys : Vec (Vec C h) n) → concat (zipWith _+v_ xs ys) ≡ concat xs +v concat ys
  concat-+ [] [] = ≡.refl
  concat-+ (x ∷ xs) (y ∷ ys) = ≡.trans (≡.cong (x +v y ++_) (concat-+ xs ys)) (≡.sym (zipWith-++ x y _ _))

-- Splitting into blocks commutes with addition.
unflatten-+ : ∀ {h} (u v : Vec C (k * h + h)) →
  unflatten (u +v v) ≡ (zipWith _+v_ (proj₁ (unflatten u)) (proj₁ (unflatten v)) , proj₂ (unflatten u) +v proj₂ (unflatten v))
unflatten-+ u v = flatten-injective _ _ (≡.trans (flatten-unflatten (u +v v))
  (≡.trans (≡.cong₂ _+v_ (≡.sym (flatten-unflatten u)) (≡.sym (flatten-unflatten v)))
  (≡.trans (zipWith-++ (concat xs) (concat ys) z w) (≡.cong (_++ (z +v w)) (≡.sym (concat-+ xs ys))))))
  where xs = proj₁ (unflatten u); z = proj₂ (unflatten u); ys = proj₁ (unflatten v); w = proj₂ (unflatten v)

-- Splitting into blocks respects pointwise equality.
unflatten-cong : ∀ {h} {u v : Vec C (k * h + h)} → Pointwise G._≈_ u v →
  Pointwise (Pointwise G._≈_) (proj₁ (unflatten u)) (proj₁ (unflatten v)) × Pointwise G._≈_ (proj₂ (unflatten u)) (proj₂ (unflatten v))
unflatten-cong {u = u} {v} eq =
  let U = unflatten u; W = unflatten v
      e = ≡.subst₂ (Pointwise G._≈_) (≡.sym (flatten-unflatten u)) (≡.sym (flatten-unflatten v)) eq
      e₁ , e₂ = PW.++⁻ (concat (proj₁ U)) (concat (proj₁ W)) e
  in PW.concat⁻ (proj₁ U) (proj₁ W) e₁ , e₂

------------------------------------------------------------------------
-- The CRT map at each level, with congruence and additivity.

record CRTLevel (e : ℕ) : Set (a ⊔ ℓ) where
  module Hₑ = AbelianGroup (H e)
  module Vₑ = AbelianGroup (V (N e))
  field
    crt      : Vec C (N e) → Res e
    cong     : ∀ {u v} → u Vₑ.≈ v → crt u Hₑ.≈ crt v
    additive : ∀ u v → crt (u Vₑ.∙ v) Hₑ.≈ crt u Hₑ.∙ crt v

-- The block step of level e + 1 over level e.
module Step {e : ℕ} (L : CRTLevel e) = PPB.Blocks (V (N e)) (H e) (CRTLevel.crt L) (CRTLevel.cong L) (CRTLevel.additive L)

private
  module Sums (n : ℕ) where
    open AbelianGroup (V n)
    open AGP (V n) using (⁻¹-∙-comm)
    open CSP commutativeSemigroup using (medial)
    open PPB (V n) (V n) using (sum)

    sum-cong : ∀ {m} {xs ys : Vec Carrier m} → Pointwise _≈_ xs ys → sum xs ≈ sum ys
    sum-cong [] = refl
    sum-cong (e ∷ es) = ∙-cong e (sum-cong es)

    sum-+ : ∀ {m} (xs ys : Vec Carrier m) → sum (zipWith _∙_ xs ys) ≈ sum xs ∙ sum ys
    sum-+ [] [] = sym (identityˡ ε)
    sum-+ (x ∷ xs) (y ∷ ys) = trans (∙-congˡ (sum-+ xs ys)) (medial x y _ _)

    -- (x + y) − (z + w) ≈ (x − z) + (y − w)
    sub-+ : ∀ x y z w → (x ∙ y) ∙ (z ∙ w) ⁻¹ ≈ (x ∙ z ⁻¹) ∙ (y ∙ w ⁻¹)
    sub-+ x y z w = trans (∙-congˡ (sym (⁻¹-∙-comm z w))) (medial x y _ _)

level : ∀ e → CRTLevel e
level zero = record { crt = id ; cong = id ; additive = λ u v → AbelianGroup.refl (H zero) }
level (suc e) = record { crt = crt′ ; cong = cong′ ; additive = additive′ }
  where
  L = level e
  module B = Step L
  module Hₑ = AbelianGroup (H e)
  module H′ = AbelianGroup (H (suc e))
  module Vₑ = AbelianGroup (V (N e))
  open Sums (N e)
  open CSP Vₑ.commutativeSemigroup using (medial)

  crt′ : Vec C (N (suc e)) → Res (suc e)
  crt′ w = B.crt (unflatten w)

  cong′ : ∀ {u v} → Pointwise G._≈_ u v → crt′ u H′.≈ crt′ v
  cong′ {u} {v} eq =
    let exs , ez = unflatten-cong {N e} {u} {v} eq
    in PW.map⁺ (λ ex → Vₑ.∙-cong ex (Vₑ.⁻¹-cong ez)) exs , CRTLevel.cong L (Vₑ.∙-cong (sum-cong exs) ez)

  tops : ∀ {m} (xs ys : Vec Vₑ.Carrier m) z w →
    Pointwise Vₑ._≈_ (map (λ x → x Vₑ.∙ (z Vₑ.∙ w) Vₑ.⁻¹) (zipWith Vₑ._∙_ xs ys))
                     (zipWith Vₑ._∙_ (map (λ x → x Vₑ.∙ z Vₑ.⁻¹) xs) (map (λ x → x Vₑ.∙ w Vₑ.⁻¹) ys))
  tops [] [] z w = []
  tops (x ∷ xs) (y ∷ ys) z w = sub-+ x y z w ∷ tops xs ys z w

  crt-+ : ∀ (U W : Vec (Vec C (N e)) k × Vec C (N e)) →
    B.crt (zipWith Vₑ._∙_ (proj₁ U) (proj₁ W) , proj₂ U Vₑ.∙ proj₂ W) H′.≈ B.crt U H′.∙ B.crt W
  crt-+ (xs , z) (ys , w) = tops xs ys z w ,
    Hₑ.trans (CRTLevel.cong L (Vₑ.trans (Vₑ.∙-congʳ (sum-+ xs ys)) (medial _ _ z w))) (CRTLevel.additive L _ _)

  additive′ : ∀ u v → crt′ (zipWith G._∙_ u v) H′.≈ crt′ u H′.∙ crt′ v
  additive′ u v = H′.trans (H′.reflexive (≡.cong B.crt (unflatten-+ u v))) (crt-+ (unflatten u) (unflatten v))

------------------------------------------------------------------------
-- Recursive diagonal equivalence (Lemma 2.5 at every level).

-- With x = shift(b, z), level (e+1) after unshift is (b, A(p·z)), A = level e.
diagonal-step : ∀ e (u : Vec (Vec C (N e)) k × Vec C (N e)) →
  Step._≈B_ (level e)
    (Step.unshift (level e) (CRTLevel.crt (level (suc e)) (flatten (Step.shift (level e) u))))
    (Step.diagonal (level e) u)
diagonal-step e u = ≡.subst (λ v → Step._≈B_ (level e) (Step.unshift (level e) (Step.crt (level e) v)) (Step.diagonal (level e) u))
  (≡.sym (unflatten-flatten (Step.shift (level e) u))) (Step.block-diagonal (level e) u)
