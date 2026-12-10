{-# OPTIONS --safe --without-K #-}
-- K independent draws from Fin N with weights P (in any commutative
-- semiring), each accepted or rejected by `acc`.
--
-- With T = Σ_d P d and q = Σ_{d rejected} P d, summing ∏ᵢ P(sᵢ) over
-- sequences s ∈ (Fin N)^K:
--   all sequences:              T^K                       (`total-mass`)
--   no accepted draw:           q^K                       (`failure`)
--   first accepted draw is x:   [acc x]·P x·G_K           (`first-hit`)
-- where G_0 = 0 and G_{K+1} = T^K + q·G_K, i.e. G_K = Σ_{j<K} q^j T^(K−1−j).
-- For a probability distribution (T = 1): failure (1−p)^K with
-- p = 1 − q; the first accepted output is x with mass P(x)·Σ_{j<K} q^j,
-- so conditioned on success it has law P(x)/p on the accepting set; and
-- Σ_{j<K} q^j is the expected number of draws used when stopping at the
-- first acceptance or after K draws (`G-one`).
-- Related: agda-probability 5342b92, Probability/RejectionSampling.agda
--   (`geometric`, the count bad^F for uniform draws of the HQC sampler).
-- Source: ePrint 2025/1332, Sections 2–3; ePrint 2011/484, Section 4.
open import Algebra.Bundles using (CommutativeSemiring)
module Combinatorics.IndependentDraws {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; not)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-nothing)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Ring.NaturalSolver R using (solve; _:=_; _:+_; _:*_; con)

-- Σ_d [d = x]·f(d) = f(x).
delta : ∀ {N} (x : Fin N) (f : Fin N → Carrier) → sum (λ d → (if does (d ≟ x) then 1# else 0#) * f d) ≈ f x
delta {suc N} Fin.zero f = trans (+-cong (*-identityˡ _) (trans (CM.sum-cong-≋ {N} {λ d → 0# * f (Fin.suc d)} {λ _ → 0#} (λ d → zeroˡ _)) (CM.sum-replicate-zero N))) (+-identityʳ _)
delta {suc N} (Fin.suc x) f = trans (+-cong (zeroˡ _) (delta x (λ d → f (Fin.suc d)))) (+-identityˡ _)

module Draws {N : ℕ} (P : Fin N → Carrier) (acc : Fin N → Bool) where

  [_] : Bool → Carrier
  [ b ] = if b then 1# else 0#

  -- Σ over sequences of length K.
  ΣV : ∀ K → (Vec (Fin N) K → Carrier) → Carrier
  ΣV zero f = f []
  ΣV (suc K) f = sum (λ d → ΣV K (λ s → f (d ∷ s)))

  weight : ∀ {K} → Vec (Fin N) K → Carrier
  weight [] = 1#
  weight (d ∷ s) = P d * weight s

  first : ∀ {K} → Vec (Fin N) K → Maybe (Fin N)
  first [] = nothing
  first (d ∷ s) = if acc d then just d else first s

  T q : Carrier
  T = sum P
  q = sum (λ d → P d * [ not (acc d) ])

  G : ℕ → Carrier
  G zero = 0#
  G (suc K) = T ^ K + q * G K

  private
    Σ-cong : ∀ {f g : Fin N → Carrier} → (∀ d → f d ≈ g d) → sum f ≈ sum g
    Σ-cong {f} {g} e = CM.sum-cong-≋ {N} {f} {g} e

    ΣV-cong : ∀ K {f g : Vec (Fin N) K → Carrier} → (∀ s → f s ≈ g s) → ΣV K f ≈ ΣV K g
    ΣV-cong zero e = e []
    ΣV-cong (suc K) e = Σ-cong (λ d → ΣV-cong K (λ s → e (d ∷ s)))

    -- Σ_s c·f(s) = c·Σ_s f(s).
    ΣV-scale : ∀ K c (f : Vec (Fin N) K → Carrier) → ΣV K (λ s → c * f s) ≈ c * ΣV K f
    ΣV-scale zero c f = refl
    ΣV-scale (suc K) c f = trans (Σ-cong (λ d → ΣV-scale K c (λ s → f (d ∷ s)))) (sym (*-distribˡ-sum c (λ d → ΣV K (λ s → f (d ∷ s)))))

    Σ-+ : (f g : Fin N → Carrier) → sum (λ d → f d + g d) ≈ sum f + sum g
    Σ-+ f g = CM.∑-distrib-+ f g

    ΣV-+ : ∀ K (f g : Vec (Fin N) K → Carrier) → ΣV K (λ s → f s + g s) ≈ ΣV K f + ΣV K g
    ΣV-+ zero f g = refl
    ΣV-+ (suc K) f g = trans (Σ-cong (λ d → ΣV-+ K (λ s → f (d ∷ s)) (λ s → g (d ∷ s)))) (Σ-+ _ _)

  total-mass : ∀ K → ΣV K weight ≈ T ^ K
  total-mass zero = refl
  total-mass (suc K) = begin
    sum (λ d → ΣV K (λ s → P d * weight s))   ≈⟨ Σ-cong (λ d → trans (ΣV-scale K (P d) weight) (*-congˡ (total-mass K))) ⟩
    sum (λ d → P d * T ^ K)                   ≈⟨ sym (*-distribʳ-sum (T ^ K) P) ⟩
    T * T ^ K ∎

  failure : ∀ K → ΣV K (λ s → weight s * [ is-nothing (first s) ]) ≈ q ^ K
  failure zero = *-identityˡ 1#
  failure (suc K) = begin
    sum (λ d → ΣV K (λ s → P d * weight s * [ is-nothing (first (d ∷ s)) ]))
      ≈⟨ Σ-cong (λ d → trans (ΣV-cong K (λ s → step d s)) (trans (ΣV-scale K _ _) (*-congˡ (failure K)))) ⟩
    sum (λ d → P d * [ not (acc d) ] * q ^ K)
      ≈⟨ sym (*-distribʳ-sum (q ^ K) (λ d → P d * [ not (acc d) ])) ⟩
    q * q ^ K ∎
    where
    step : ∀ d (s : Vec (Fin N) K) → P d * weight s * [ is-nothing (first (d ∷ s)) ] ≈ P d * [ not (acc d) ] * (weight s * [ is-nothing (first s) ])
    step d s with acc d
    ... | true = solve 3 (λ p w b → p :* w :* con 0 := p :* con 0 :* (w :* b)) refl (P d) (weight s) [ is-nothing (first s) ]
    ... | false = solve 3 (λ p w b → p :* w :* b := p :* con 1 :* (w :* b)) refl (P d) (weight s) [ is-nothing (first s) ]

  -- The first accepted draw is x.
  hits : Fin N → Maybe (Fin N) → Bool
  hits x (just d) = does (d ≟ x)
  hits x nothing = false

  first-hit : ∀ x K → ΣV K (λ s → weight s * [ hits x (first s) ]) ≈ [ acc x ] * P x * G K
  first-hit x zero = trans (*-identityˡ 0#) (sym (zeroʳ _))
  first-hit x (suc K) = begin
    sum (λ d → ΣV K (λ s → P d * weight s * [ hits x (first (d ∷ s)) ]))
      ≈⟨ Σ-cong (λ d → trans (ΣV-cong K (λ s → step d s)) (trans (ΣV-+ K _ _) (+-cong (ΣV-scale K (a d) weight) (ΣV-scale K (r d) _)))) ⟩
    sum (λ d → a d * ΣV K weight + r d * ΣV K (λ s → weight s * [ hits x (first s) ]))
      ≈⟨ Σ-cong (λ d → +-cong (*-congˡ (total-mass K)) (*-congˡ (first-hit x K))) ⟩
    sum (λ d → a d * T ^ K + r d * H)
      ≈⟨ trans (Σ-+ _ _) (+-cong (sym (*-distribʳ-sum (T ^ K) a)) (sym (*-distribʳ-sum H r))) ⟩
    sum a * T ^ K + q * H
      ≈⟨ +-congʳ (*-congʳ (trans (Σ-cong (λ d → solve 3 (λ c e p → c :* e :* p := e :* (c :* p)) refl [ acc d ] [ does (d ≟ x) ] (P d))) (delta x (λ d → [ acc d ] * P d)))) ⟩
    [ acc x ] * P x * T ^ K + q * H
      ≈⟨ solve 4 (λ c t g Q → c :* t :+ Q :* (c :* g) := c :* (t :+ Q :* g)) refl ([ acc x ] * P x) (T ^ K) (G K) q ⟩
    [ acc x ] * P x * (T ^ K + q * G K) ∎
    where
    H = [ acc x ] * P x * G K
    a r : Fin N → Carrier
    a d = [ acc d ] * [ does (d ≟ x) ] * P d
    r d = P d * [ not (acc d) ]
    step : ∀ d (s : Vec (Fin N) K) → P d * weight s * [ hits x (first (d ∷ s)) ] ≈ a d * weight s + r d * (weight s * [ hits x (first s) ])
    step d s with acc d
    ... | true = solve 4 (λ p w e b → p :* w :* e := con 1 :* e :* p :* w :+ p :* con 0 :* (w :* b)) refl (P d) (weight s) [ does (d ≟ x) ] [ hits x (first s) ]
    ... | false = solve 4 (λ p w e b → p :* w :* b := con 0 :* e :* p :* w :+ p :* con 1 :* (w :* b)) refl (P d) (weight s) [ does (d ≟ x) ] [ hits x (first s) ]

  -- For a probability distribution (T = 1): G_K = 1 + q + … + q^(K−1).
  geometric : ℕ → Carrier
  geometric zero = 0#
  geometric (suc K) = 1# + q * geometric K

  G-one : T ≈ 1# → ∀ K → G K ≈ geometric K
  G-one T≈1 zero = refl
  G-one T≈1 (suc K) = +-cong (one K) (*-congˡ (G-one T≈1 K))
    where
    one : ∀ K → T ^ K ≈ 1#
    one zero = refl
    one (suc K) = trans (*-cong T≈1 (one K)) (*-identityˡ 1#)
