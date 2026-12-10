{-# OPTIONS --safe --without-K #-}
-- Sums over all subsets of Fin m, and a decomposition inequality.
--
-- Subsets are Boolean vectors (decidable equality, no function
-- extensionality needed). `ΣV h` sums h over all 2^m vectors. Besides
-- linearity and monotonicity, the point-mass identity
--   Σ_v [v = c]·h(v) = h(c)                                      (`point`)
-- gives a decomposition inequality (`decompose`): if every pair (F, e)
-- is sent to (γ F e, ρ F e) with F recoverable as join (γ F e) (ρ F e),
-- and L(F, e) ≤ R(γ F e, e, ρ F e) with R ≥ 0, then
--   Σ_F Σ_e L(F, e) ≤ Σ_e Σ_C Σ_{F′} R(C, e, F′),
-- because each (C, e, F′) is hit by at most one F.
-- Used for the rooted cluster inequality (`Combinatorics.ClusterRooted`).
open import Algebra.Bundles using (CommutativeSemiring)
open import Probability.Order using (Ordered)
module Combinatorics.SubsetSums {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) (O : Ordered R ℓ′) where

open CommutativeSemiring R
open Ordered O
open import Probability.Order R using (module Properties)
open Properties O using (≤-refl)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.Properties using () renaming (_≟_ to _≟B_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Properties using (≡-dec; ∷-injectiveˡ; ∷-injectiveʳ)
open import Relation.Nullary using (does; yes; no; Dec)
import Relation.Binary.PropositionalEquality as PE
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

ΣV : ∀ {m} → (Vec Bool m → Carrier) → Carrier
ΣV {zero} h = h []
ΣV {suc m} h = ΣV (λ v → h (true ∷ v)) + ΣV (λ v → h (false ∷ v))

_≟V_ : ∀ {m} (u v : Vec Bool m) → Dec (u PE.≡ v)
_≟V_ = ≡-dec _≟B_

ΣV-cong : ∀ {m} {f g : Vec Bool m → Carrier} → (∀ v → f v ≈ g v) → ΣV f ≈ ΣV g
ΣV-cong {zero} e = e []
ΣV-cong {suc m} e = +-cong (ΣV-cong (λ v → e (true ∷ v))) (ΣV-cong (λ v → e (false ∷ v)))

ΣV-+ : ∀ {m} (f g : Vec Bool m → Carrier) → ΣV (λ v → f v + g v) ≈ ΣV f + ΣV g
ΣV-+ {zero} f g = refl
ΣV-+ {suc m} f g = trans (+-cong (ΣV-+ {m} (λ v → f (true ∷ v)) (λ v → g (true ∷ v))) (ΣV-+ {m} (λ v → f (false ∷ v)) (λ v → g (false ∷ v)))) (+-interchange _ _ _ _)
  where open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using () renaming (interchange to +-interchange)

ΣV-scale : ∀ {m} a (f : Vec Bool m → Carrier) → ΣV (λ v → a * f v) ≈ a * ΣV f
ΣV-scale {zero} a f = refl
ΣV-scale {suc m} a f = trans (+-cong (ΣV-scale {m} a (λ v → f (true ∷ v))) (ΣV-scale {m} a (λ v → f (false ∷ v)))) (sym (distribˡ a _ _))

ΣV-mono : ∀ {m} {f g : Vec Bool m → Carrier} → (∀ v → f v ≤ g v) → ΣV f ≤ ΣV g
ΣV-mono {zero} h = h []
ΣV-mono {suc m} h = +-mono (ΣV-mono (λ v → h (true ∷ v))) (ΣV-mono (λ v → h (false ∷ v)))

ΣV-nonneg : ∀ {m} {f : Vec Bool m → Carrier} → (∀ v → 0# ≤ f v) → 0# ≤ ΣV f
ΣV-nonneg {zero} h = h []
ΣV-nonneg {suc m} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (ΣV-nonneg (λ v → h (true ∷ v))) (ΣV-nonneg (λ v → h (false ∷ v))))

-- Exchanging two subset sums, and a subset sum with a Fin sum.
ΣV-comm : ∀ {m k} (f : Vec Bool m → Vec Bool k → Carrier) → ΣV (λ u → ΣV (λ v → f u v)) ≈ ΣV (λ v → ΣV (λ u → f u v))
ΣV-comm {zero} f = refl
ΣV-comm {suc m} {k} f = trans (+-cong (ΣV-comm {m} {k} (λ u v → f (true ∷ u) v)) (ΣV-comm {m} {k} (λ u v → f (false ∷ u) v))) (sym (ΣV-+ {k} (λ v → ΣV (λ u → f (true ∷ u) v)) (λ v → ΣV (λ u → f (false ∷ u) v))))

ΣV-Σ : ∀ {m k} (f : Vec Bool m → Fin k → Carrier) → ΣV (λ u → sum {k} (f u)) ≈ sum {k} (λ i → ΣV (λ u → f u i))
ΣV-Σ {zero} f = refl
ΣV-Σ {suc m} {k} f = trans (+-cong (ΣV-Σ (λ v → f (true ∷ v))) (ΣV-Σ (λ v → f (false ∷ v)))) (sym (Algebra.Properties.CommutativeMonoid.Sum.∑-distrib-+ +-commutativeMonoid {k} (λ i → ΣV (λ u → f (true ∷ u) i)) (λ i → ΣV (λ u → f (false ∷ u) i))))
  where import Algebra.Properties.CommutativeMonoid.Sum

private
  head-test : ∀ {m} x y (u v : Vec Bool m) → does ((x ∷ u) ≟V (y ∷ v)) PE.≡ (does (x ≟B y) Data.Bool.Base.∧ does (u ≟V v))
  head-test x y u v with x ≟B y | u ≟V v
  ... | yes PE.refl | yes PE.refl = PE.refl
  ... | yes PE.refl | no ne = PE.refl
  ... | no ne | _ = PE.refl

  zero-sum : ∀ {m} → ΣV {m} (λ _ → 0#) ≈ 0#
  zero-sum {zero} = refl
  zero-sum {suc m} = trans (+-cong (zero-sum {m}) (zero-sum {m})) (+-identityˡ 0#)

-- Σ_v [v = c]·h(v) = h(c).
point : ∀ {m} (c : Vec Bool m) (h : Vec Bool m → Carrier) → ΣV (λ v → [ does (v ≟V c) ] * h v) ≈ h c
point {zero} [] h = *-identityˡ (h [])
point {suc m} (true ∷ c) h = trans (+-cong
    (trans (ΣV-cong λ v → *-congʳ (reflexive (PE.cong [_] (head-test true true v c)))) (point c (λ v → h (true ∷ v))))
    (trans (ΣV-cong λ v → trans (*-congʳ (reflexive (PE.cong [_] (head-test false true v c)))) (zeroˡ _)) (zero-sum {m})))
  (+-identityʳ _)
point {suc m} (false ∷ c) h = trans (+-cong
    (trans (ΣV-cong λ v → trans (*-congʳ (reflexive (PE.cong [_] (head-test true false v c)))) (zeroˡ _)) (zero-sum {m}))
    (trans (ΣV-cong λ v → *-congʳ (reflexive (PE.cong [_] (head-test false false v c)))) (point c (λ v → h (false ∷ v)))))
  (+-identityˡ _)

private
  ind-nonneg : ∀ b → 0# ≤ [ b ]
  ind-nonneg true = 0≤1
  ind-nonneg false = ≤-refl

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

  -- [a]·[b] ≤ [c] when a ∧ b implies c.
  ind-≤ : ∀ a b c → (a PE.≡ true → b PE.≡ true → c PE.≡ true) → [ a ] * [ b ] ≤ [ c ]
  ind-≤ true true c h rewrite h PE.refl PE.refl = ≤-reflexive (*-identityˡ 1#)
  ind-≤ true false c h = ≤-trans (≤-reflexive (zeroʳ 1#)) (ind-nonneg c)
  ind-≤ false b c h = ≤-trans (≤-reflexive (zeroˡ _)) (ind-nonneg c)

  does-≡ : ∀ {m} {u v : Vec Bool m} → does (u ≟V v) PE.≡ true → u PE.≡ v
  does-≡ {u = u} {v} e with u ≟V v
  ... | yes p = p
  does-≡ () | no _

  does-refl : ∀ {m} (u : Vec Bool m) → does (u ≟V u) PE.≡ true
  does-refl u with u ≟V u
  ... | yes _ = PE.refl
  ... | no ne = Data.Empty.⊥-elim (ne PE.refl)
    where import Data.Empty

decompose : ∀ {m k} (L : Vec Bool m → Fin k → Carrier) (Rt : Vec Bool m → Fin k → Vec Bool m → Carrier)
  (γ ρ : Vec Bool m → Fin k → Vec Bool m) (join : Vec Bool m → Vec Bool m → Vec Bool m) →
  (∀ F e → join (γ F e) (ρ F e) PE.≡ F) →
  (∀ F e → L F e ≤ Rt (γ F e) e (ρ F e)) →
  (∀ C e F′ → 0# ≤ Rt C e F′) →
  ΣV (λ F → sum {k} (λ e → L F e)) ≤ sum {k} (λ e → ΣV (λ C → ΣV (λ F′ → Rt C e F′)))
decompose {m} {k} L Rt γ ρ join rebuild bound nonneg = begin
  ΣV (λ F → sum {k} (λ e → L F e))
    ∼⟨ ΣV-mono (λ F → sum-mono k (λ e → bound F e)) ⟩
  ΣV (λ F → sum {k} (λ e → Rt (γ F e) e (ρ F e)))
    ≈⟨ ΣV-cong (λ F → sum-cong-≋ {k} (λ e → sym (trans (point (γ F e) (λ C → ΣV (λ F′ → [ does (F′ ≟V ρ F e) ] * Rt C e F′)))
         (point (ρ F e) (λ F′ → Rt (γ F e) e F′))))) ⟩
  ΣV (λ F → sum {k} (λ e → ΣV (λ C → [ does (C ≟V γ F e) ] * ΣV (λ F′ → [ does (F′ ≟V ρ F e) ] * Rt C e F′))))
    ≈⟨ ΣV-Σ (λ F e → ΣV (λ C → [ does (C ≟V γ F e) ] * ΣV (λ F′ → [ does (F′ ≟V ρ F e) ] * Rt C e F′))) ⟩
  sum {k} (λ e → ΣV (λ F → ΣV (λ C → [ does (C ≟V γ F e) ] * ΣV (λ F′ → [ does (F′ ≟V ρ F e) ] * Rt C e F′))))
    ≈⟨ sum-cong-≋ {k} (λ e → trans (ΣV-comm {m} {m} (λ F C → [ does (C ≟V γ F e) ] * ΣV (λ F′ → [ does (F′ ≟V ρ F e) ] * Rt C e F′)))
         (ΣV-cong λ C → trans (ΣV-cong λ F → trans (sym (ΣV-scale [ does (C ≟V γ F e) ] (λ F′ → [ does (F′ ≟V ρ F e) ] * Rt C e F′)))
              (ΣV-cong λ F′ → arrange [ does (C ≟V γ F e) ] [ does (F′ ≟V ρ F e) ] (Rt C e F′)))
           (ΣV-comm {m} {m} (λ F F′ → ([ does (C ≟V γ F e) ] * [ does (F′ ≟V ρ F e) ]) * Rt C e F′)))) ⟩
  sum {k} (λ e → ΣV (λ C → ΣV (λ F′ → ΣV (λ F → ([ does (C ≟V γ F e) ] * [ does (F′ ≟V ρ F e) ]) * Rt C e F′))))
    ≈⟨ sum-cong-≋ {k} (λ e → ΣV-cong λ C → ΣV-cong λ F′ → trans (ΣV-cong λ F → *-comm ([ does (C ≟V γ F e) ] * [ does (F′ ≟V ρ F e) ]) (Rt C e F′)) (ΣV-scale (Rt C e F′) (λ F → [ does (C ≟V γ F e) ] * [ does (F′ ≟V ρ F e) ]))) ⟩
  sum {k} (λ e → ΣV (λ C → ΣV (λ F′ → Rt C e F′ * ΣV (λ F → [ does (C ≟V γ F e) ] * [ does (F′ ≟V ρ F e) ]))))
    ∼⟨ sum-mono k (λ e → ΣV-mono λ C → ΣV-mono λ F′ → ≤-trans (*-mono-nonneg (nonneg C e F′) (at-most-one C e F′)) (≤-reflexive (*-identityʳ _))) ⟩
  sum {k} (λ e → ΣV (λ C → ΣV (λ F′ → Rt C e F′))) ∎
  where
  open import Relation.Binary.Reasoning.Preorder (record { Carrier = Carrier ; _≈_ = _≈_ ; _≲_ = _≤_ ; isPreorder = record { isEquivalence = isEquivalence ; reflexive = ≤-reflexive ; trans = ≤-trans } })
  sum-mono : ∀ n {f g : Fin n → Carrier} → (∀ i → f i ≤ g i) → sum {n} f ≤ sum {n} g
  sum-mono zero h = ≤-refl
  sum-mono (suc n) h = +-mono (h Data.Fin.Base.zero) (sum-mono n (λ i → h (Data.Fin.Base.suc i)))
    where import Data.Fin.Base
  arrange : ∀ x y z → x * (y * z) ≈ (x * y) * z
  arrange x y z = sym (*-assoc x y z)
  -- At most one F is sent to (C, F′): F = join C F′.
  at-most-one : ∀ C e F′ → ΣV (λ F → [ does (C ≟V γ F e) ] * [ does (F′ ≟V ρ F e) ]) ≤ 1#
  at-most-one C e F′ = ≤-trans (ΣV-mono (λ F → ind-≤ _ _ (does (F ≟V join C F′)) (λ p q →
      PE.subst (λ G → does (F ≟V G) PE.≡ true) (PE.sym (PE.cong₂ join (does-≡ p) (does-≡ q)))
        (PE.subst (λ G → does (F ≟V G) PE.≡ true) (PE.sym (rebuild F e)) (does-refl F)))))
    (≤-reflexive (trans (ΣV-cong {m} (λ F → sym (*-identityʳ [ does (F ≟V join C F′) ]))) (point (join C F′) (λ _ → 1#))))
