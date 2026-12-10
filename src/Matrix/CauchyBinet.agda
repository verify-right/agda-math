{-# OPTIONS --safe --without-K #-}
-- The Cauchy–Binet formula.
--
-- For A (d × k) and B (k × d) over a commutative ring,
--   det(AB) = Σ_S det(B_S)·det(A^S)                       (`cauchy-binet`),
-- summed over the increasing words S = (s₁ < … < s_d) in Fin k (the
-- d-element subsets), where B_S has the rows s₁, …, s_d of B and A^S the
-- columns s₁, …, s_d of A. The sum runs over all words with weight
-- [S increasing] (`increasing-weight`).
-- Proof: both sides are multilinear in the rows of A (`Multilinear`), and
-- a multilinear Φ is determined by its values on matrices with unit rows,
--   Φ(A) = Σ_σ term(A, σ)·Φ(e_{σ₁}, …, e_{σ_d})        (`expansion`).
-- For unit rows e_v, the left side is det(B_v) = ε(v)·det(B_{sort v}); on
-- the right only S = sort v contributes, because for increasing S and w the
-- d × d matrix (δ(wᵢ, s_j)) has determinant δ(w, S) (`unit-minor`).
-- References: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea,
--   1959, Chapter I, §2 (Binet–Cauchy formula). Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b has no Cauchy–Binet theorem;
--   its `Matrix.det_mul` (Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean)
--   is the case k = d, here `Matrix.Determinant.det-mul`.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/LinearAlgebra/MinorProducts.lean,
--   `New.det_mul_eq_sum_minors` (direct port; the Lean proof also
--   evaluates an alternating multilinear map on basis vectors; subsets are
--   increasing words here).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.CauchyBinet {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Level
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; allFin)
open import Data.Vec.Properties using (≡-dec; map-lookup-allFin; map-∘)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; does; ¬_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Alternating R using (alt-map)
import Algebra.Alternating
open import Matrix.Base semiring using (I; delta-left; delta-right)
open import Matrix.Determinant.Sign R
open import Matrix.Determinant R
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

private
  variable k m : ℕ

------------------------------------------------------------------------
-- Unit rows

I-diag : ∀ {n} (a : Fin n) → I a a ≈ 1#
I-diag Fin.zero = refl
I-diag (Fin.suc a) = I-diag a

I-off : ∀ {n} {a b : Fin n} → ¬ a P.≡ b → I a b ≈ 0#
I-off {a = Fin.zero} {Fin.zero} ne = ⊥-elim (ne P.refl)
I-off {a = Fin.zero} {Fin.suc b} ne = refl
I-off {a = Fin.suc a} {Fin.zero} ne = refl
I-off {a = Fin.suc a} {Fin.suc b} ne = I-off (λ eq → ne (P.cong Fin.suc eq))

term-units-same : ∀ {d} (w : Vec (Fin m) d) → term (map I w) w ≈ 1#
term-units-same [] = refl
term-units-same (a ∷ w) = trans (*-cong (I-diag a) (term-units-same w)) (*-identityˡ 1#)

term-units-diff : ∀ {d} (w τ : Vec (Fin m) d) → ¬ w P.≡ τ → term (map I w) τ ≈ 0#
term-units-diff [] [] ne = ⊥-elim (ne P.refl)
term-units-diff (a ∷ w) (b ∷ τ) ne with a ≟ b
... | no a≢b = trans (*-congʳ (I-off a≢b)) (zeroˡ _)
... | yes P.refl = trans (*-congˡ (term-units-diff w τ (λ eq → ne (P.cong (a ∷_) eq)))) (zeroʳ _)

-- Σ_τ term(e_v, τ)·f(τ) = f(v).
pick : ∀ {d} (v : Vec (Fin m) d) (f : Vec (Fin m) d → Carrier) → box (λ τ → term (map I v) τ * f τ) ≈ f v
pick {d = d} v f = trans (box-cong {d = d} (λ τ → *-comm _ _)) (weighted-units f v)

------------------------------------------------------------------------
-- Multilinear functions of rows

Multilinear : ∀ {d} → (Vec (Row k) d → Carrier) → Set (c Level.⊔ ℓ)
Multilinear {d = zero} Φ = ⊤
Multilinear {k = k} {d = suc d} Φ = (∀ r rs → Φ (r ∷ rs) ≈ sum (λ a → r a * Φ (I a ∷ rs))) × (∀ r → Multilinear (λ rs → Φ (r ∷ rs)))

expansion : ∀ {d} {Φ : Vec (Row k) d → Carrier} → Multilinear Φ → ∀ rs → Φ rs ≈ box (λ σ → term rs σ * Φ (map I σ))
expansion {d = zero} _ [] = sym (*-identityˡ _)
expansion {k = k} {d = suc d} {Φ} (head , rest) (r ∷ rs) = begin
  Φ (r ∷ rs)
    ≈⟨ head r rs ⟩
  sum (λ a → r a * Φ (I a ∷ rs))
    ≈⟨ sum-cong-≋ {k} (λ a → *-congˡ (expansion (rest (I a)) rs)) ⟩
  sum (λ a → r a * box (λ σ → term rs σ * Φ (I a ∷ map I σ)))
    ≈⟨ sum-cong-≋ {k} (λ a → trans (sym (box-scale {d = d} (r a) _)) (box-cong {d = d} (λ σ → sym (*-assoc _ _ _)))) ⟩
  sum (λ a → box (λ σ → (r a * term rs σ) * Φ (I a ∷ map I σ))) ∎

private
  ml-cong : ∀ {d} {Φ Ψ : Vec (Row k) d → Carrier} → (∀ rs → Φ rs ≈ Ψ rs) → Multilinear Φ → Multilinear Ψ
  ml-cong {d = zero} e _ = tt
  ml-cong {k = k} {d = suc d} e (head , rest) =
    (λ r rs → trans (sym (e _)) (trans (head r rs) (sum-cong-≋ {k} (λ a → *-congˡ (e _)))))
    , λ r → ml-cong (λ rs → e (r ∷ rs)) (rest r)

  ml-scale : ∀ {d} x {Φ : Vec (Row k) d → Carrier} → Multilinear Φ → Multilinear (λ rs → x * Φ rs)
  ml-scale {d = zero} x _ = tt
  ml-scale {k = k} {d = suc d} x (head , rest) =
    (λ r rs → trans (*-congˡ (head r rs)) (trans (*-distribˡ-sum {k} x _)
       (sum-cong-≋ {k} (λ a → solve 3 (λ x p q → x :* (p :* q) := p :* (x :* q)) refl x _ _))))
    , λ r → ml-scale x (rest r)

  ml-zero : ∀ {d} → Multilinear {k = k} {d = d} (λ _ → 0#)
  ml-zero {d = zero} = tt
  ml-zero {k = k} {d = suc d} = (λ r rs → sym (trans (sum-cong-≋ {k} (λ a → zeroʳ (r a))) (zero-sum k))) , λ r → ml-zero
    where
    zero-sum : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
    zero-sum zero = refl
    zero-sum (suc n) = trans (+-identityˡ _) (zero-sum n)

  ml-+ : ∀ {d} {Φ Ψ : Vec (Row k) d → Carrier} → Multilinear Φ → Multilinear Ψ → Multilinear (λ rs → Φ rs + Ψ rs)
  ml-+ {d = zero} _ _ = tt
  ml-+ {k = k} {d = suc d} (hΦ , rΦ) (hΨ , rΨ) =
    (λ r rs → trans (+-cong (hΦ r rs) (hΨ r rs)) (trans (sym (∑-distrib-+ {k} _ _)) (sum-cong-≋ {k} (λ a → sym (distribˡ (r a) _ _)))))
    , λ r → ml-+ (rΦ r) (rΨ r)

  ml-sum : ∀ {d n} (Φ : Fin n → Vec (Row k) d → Carrier) → (∀ i → Multilinear (Φ i)) → Multilinear (λ rs → sum (λ i → Φ i rs))
  ml-sum {n = zero} Φ h = ml-zero
  ml-sum {n = suc n} Φ h = ml-+ (h Fin.zero) (ml-sum (λ i → Φ (Fin.suc i)) (λ i → h (Fin.suc i)))

  ml-box : ∀ {d e} (Φ : Vec (Fin m) e → Vec (Row k) d → Carrier) → (∀ S → Multilinear (Φ S)) →
    Multilinear (λ rs → box (λ S → Φ S rs))
  ml-box {e = zero} Φ h = h []
  ml-box {e = suc e} Φ h = ml-sum (λ a rs → box (λ S → Φ (a ∷ S) rs)) (λ a → ml-box (λ S → Φ (a ∷ S)) (λ S → h (a ∷ S)))

  term-multilinear : ∀ {d} (τ : Vec (Fin k) d) → Multilinear (λ rs → term rs τ)
  term-multilinear [] = tt
  term-multilinear {k = k} (b ∷ τ) =
    (λ r rs → sym (trans (sum-cong-≋ {k} (λ a → sym (*-assoc (r a) (I a b) _))) (trans (sym (*-distribʳ-sum {k} _ (λ a → r a * I a b)))
                 (*-congʳ (delta-right b r)))))
    , λ r → ml-scale (r b) (term-multilinear τ)

-- D is multilinear in its rows.
D-multilinear : ∀ {d} → Multilinear {k = k} {d = d} D
D-multilinear {k = k} {d = d} = ml-box {m = k} (λ σ rs → ε σ * term rs σ) (λ σ → ml-scale (ε σ) (term-multilinear σ))

------------------------------------------------------------------------
-- Minors

-- The columns s₁, …, s_d of a row.
restrict : ∀ {d} → Vec (Fin k) d → Row k → Row d
restrict S r j = r (lookup S j)

increasing-weight : ∀ {d} → Vec (Fin k) d → Carrier
increasing-weight S = if does (increasing? 0 S) then 1# else 0#
  where open import Data.Bool.Base using (if_then_else_)

private
  term-restrict : ∀ {d e} (S : Vec (Fin k) e) (rs : Vec (Row k) d) σ → term (map (restrict S) rs) σ P.≡ term rs (map (lookup S) σ)
  term-restrict S [] [] = P.refl
  term-restrict S (r ∷ rs) (a ∷ σ) = P.cong (r (lookup S a) *_) (term-restrict S rs σ)

  minor-multilinear : ∀ {d} (S : Vec (Fin k) d) → Multilinear (λ rs → D (map (restrict S) rs))
  minor-multilinear {d = d} S = ml-cong (λ rs → box-cong {d = d} (λ σ → *-congˡ (reflexive (P.sym (term-restrict S rs σ)))))
    (ml-box (λ σ rs → ε σ * term rs (map (lookup S) σ)) (λ σ → ml-scale (ε σ) (term-multilinear (map (lookup S) σ))))

  product-multilinear : ∀ {d} (B : Fin k → Row d) → Multilinear (λ rs → D (rows-times rs B))
  product-multilinear {k = k} {d = d} B = ml-cong {Φ = λ rs → box {m = k} {d = d} (λ τ → term rs τ * D (map B τ))} (λ rs → sym (product-expansion rs B))
    (ml-box {m = k} (λ τ rs → term rs τ * D (map B τ)) (λ τ → ml-cong (λ rs → *-comm _ _) (ml-scale (D (map B τ)) (term-multilinear τ))))

  -- For increasing S and w, det(δ(wᵢ, s_j)) = δ(w, S).
  unit-minor : ∀ {d} (S : Vec (Fin k) d) (w : Vec (Fin k) d) → Increasing 0 S → Increasing 0 w →
    D (map (restrict S) (map I w)) ≈ term (map I w) S
  unit-minor {d = d} S w incS incw = begin
    box (λ σ → ε σ * term (map (restrict S) (map I w)) σ)
      ≈⟨ box-cong {d = d} (λ σ → trans (*-congˡ (reflexive (term-restrict S (map I w) σ))) (point σ)) ⟩
    box (λ σ → term (map I (allFin d)) σ * (ε σ * term (map I w) S))
      ≈⟨ pick (allFin d) (λ σ → ε σ * term (map I w) S) ⟩
    ε (allFin d) * term (map I w) S
      ≈⟨ trans (*-congʳ (ε-identity d)) (*-identityˡ _) ⟩
    term (map I w) S ∎
    where
    point : ∀ σ → ε σ * term (map I w) (map (lookup S) σ) ≈ term (map I (allFin d)) σ * (ε σ * term (map I w) S)
    point σ with ≡-dec _≟_ w (map (lookup S) σ)
    ... | yes eq = trans (*-congˡ (trans (reflexive (P.cong (λ t → term (map I w) t) (P.sym eq))) (term-units-same w)))
          (sym (trans (*-cong (trans (reflexive (P.cong (λ t → term (map I t) σ) (P.sym σ≡id))) (term-units-same σ))
                              (*-congˡ (trans (reflexive (P.cong (term (map I w)) (P.sym w≡S))) (term-units-same w))))
                       (*-identityˡ _)))
      where
      σ≡id : σ P.≡ allFin d
      σ≡id = increasing-identity σ (pullback-increasing S incS σ (P.subst (Increasing 0) eq incw))
      w≡S : w P.≡ S
      w≡S = P.trans eq (P.trans (P.cong (map (lookup S)) σ≡id) (map-lookup-allFin S))
    ... | no ne with ≡-dec _≟_ σ (allFin d)
    ...   | yes σ≡id = trans (*-congˡ (term-units-diff w _ ne)) (trans (zeroʳ _) (sym (trans (*-congˡ (trans (*-congˡ
              (term-units-diff w S (λ w≡S → ne (P.trans w≡S (P.sym (P.trans (P.cong (map (lookup S)) σ≡id) (map-lookup-allFin S)))))))
              (zeroʳ _))) (zeroʳ _))))
    ...   | no σ≢id = trans (*-congˡ (term-units-diff w _ ne)) (trans (zeroʳ _) (sym (trans (*-congʳ
              (term-units-diff (allFin d) σ (λ eq → σ≢id (P.sym eq)))) (zeroˡ _))))

------------------------------------------------------------------------
-- Cauchy–Binet

cauchy-binet : ∀ {d} (rs : Vec (Row k) d) (B : Fin k → Row d) →
  D (rows-times rs B) ≈ box {m = k} {d = d} (λ S → increasing-weight S * (D (map B S) * D (map (restrict S) rs)))
cauchy-binet {k = k} {d = d} rs B = begin
  D (rows-times rs B)
    ≈⟨ expansion (product-multilinear B) rs ⟩
  box {m = k} {d = d} (λ σ → term rs σ * D (rows-times (map I σ) B))
    ≈⟨ box-cong {d = d} (λ σ → *-congˡ (units σ)) ⟩
  box {m = k} {d = d} (λ σ → term rs σ * Φ (map I σ))
    ≈⟨ expansion right-multilinear rs ⟨
  Φ rs ∎
  where
  box-zero′ : ∀ e → box {m = k} {d = e} (λ _ → 0#) ≈ 0#
  box-zero′ e = trans (box-cong {d = e} {F = λ _ → 0#} {G = λ _ → 0# * 0#} (λ _ → sym (zeroˡ 0#))) (trans (box-scale {d = e} 0# (λ _ → 0#)) (zeroˡ _))
  Φ : Vec (Row k) d → Carrier
  Φ rs = box {m = k} {d = d} (λ S → increasing-weight S * (D (map B S) * D (map (restrict S) rs)))

  right-multilinear : Multilinear Φ
  right-multilinear = ml-box {m = k} (λ S rs → increasing-weight S * (D (map B S) * D (map (restrict S) rs)))
    (λ S → ml-cong (λ rs → *-assoc _ _ _) (ml-scale (increasing-weight S * D (map B S)) (minor-multilinear S)))

  Ψ : Vec (Fin k) d → Vec (Fin k) d → Carrier
  Ψ S v = D (map (restrict S) (map I v))

  Ψ-sort : ∀ S v → Ψ S v ≈ ε v * Ψ S (sort v)
  Ψ-sort S v = sort-alternating
    (Algebra.Alternating.alt-cong R {G = λ v → D (map (λ a → restrict S (I a)) v)} {H = Ψ S} (λ v → reflexive (P.cong D (map-∘ (restrict S) I v)))
      (alt-map (λ a → restrict S (I a)) (D-alternating d))) v

  left : ∀ v → D (rows-times (map I v) B) ≈ ε v * D (map B (sort v))
  left v = trans (product-expansion (map I v) B) (trans (pick v (λ τ → D (map B τ)))
    (sort-alternating (alt-map B (D-alternating d)) v))

  units : ∀ v → D (rows-times (map I v) B) ≈ Φ (map I v)
  units v with sort-classify v
  ... | inj₂ adj = trans (left v) (trans (*-congʳ (ε-repeated v adj)) (trans (zeroˡ _) (sym (trans
          (box-cong {d = d} (λ S → trans (*-congˡ (*-congˡ (trans (Ψ-sort S v) (trans (*-congʳ (ε-repeated v adj)) (zeroˡ _)))))
                                   (trans (*-congˡ (zeroʳ _)) (zeroʳ _))))
          (box-zero′ d)))))
  ... | inj₁ incw = sym (begin
    box {m = k} {d = d} (λ S → increasing-weight S * (D (map B S) * Ψ S v))
      ≈⟨ box-cong {d = d} point ⟩
    box {m = k} {d = d} (λ S → term (map I w) S * (increasing-weight S * (D (map B S) * ε v)))
      ≈⟨ pick w (λ S → increasing-weight S * (D (map B S) * ε v)) ⟩
    increasing-weight w * (D (map B w) * ε v)
      ≈⟨ trans (*-congʳ (weight-one w incw)) (trans (*-identityˡ _) (*-comm _ _)) ⟩
    ε v * D (map B w)
      ≈⟨ left v ⟨
    D (rows-times (map I v) B) ∎)
    where
    w = sort v
    point : ∀ S → increasing-weight S * (D (map B S) * Ψ S v) ≈ term (map I w) S * (increasing-weight S * (D (map B S) * ε v))
    point S with increasing? 0 S
    ... | yes incS = trans (*-congˡ (*-congˡ (trans (Ψ-sort S v) (*-congˡ (unit-minor S w incS incw)))))
          (solve 4 (λ i b e t → i :* (b :* (e :* t)) := t :* (i :* (b :* e))) refl 1# (D (map B S)) (ε v) (term (map I w) S))
    ... | no _ = trans (zeroˡ _) (sym (trans (*-congˡ (zeroˡ _)) (zeroʳ _)))
    weight-one : ∀ w → Increasing 0 w → increasing-weight w ≈ 1#
    weight-one w inc with increasing? 0 w
    ... | yes _ = refl
    ... | no ¬inc = ⊥-elim (¬inc inc)
