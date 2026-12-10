{-# OPTIONS --safe --without-K #-}
-- The sum-check protocol for multilinear polynomials: completeness and
-- the algebraic core of soundness.
--
-- A multilinear polynomial in n variables is given by its table
-- w : {0,1}ⁿ → R and evaluated by `mle`. The prover claims Σ_b w(b) = c.
-- In round 1 the honest prover sends the values (g₀, g₁) at X = 0, 1 of
--   g(X) = Σ_{b ∈ {0,1}ⁿ⁻¹} MLE(w)(X, b),
-- a polynomial of degree ≤ 1. The verifier checks g₀ + g₁ = c, picks r and
-- continues with claim (1 − r)g₀ + r g₁ about the table w restricted to
-- X = r (`fold`). After n rounds it checks the final claim with one
-- oracle query MLE(w)(r₁, …, rₙ).
-- Results:
--   * the honest prover is always accepted (`completeness`);
--   * if the verifier accepts a false claim, then in some round the sent
--     line differs from the honest line but agrees with it at the
--     challenge rᵢ (`soundness`; needs decidable equality on R).
-- Over a field two distinct lines meet in at most one point, so a uniform
-- challenge from a finite field F makes each such round happen with
-- probability ≤ 1/|F| and a false claim survive with probability ≤ n/|F|;
-- that probability bound is not formalized here.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Computability/Complexity/MultilinearExtensionSumcheck.lean,
--   `multilinearSumcheck_roundPoly_linear`, `multilinearSumcheck_complete`,
--   `multilinearSumcheck_sound` (constructive counterpart: soundness as a
--   deterministic bad-round witness instead of a probability bound).
-- Reference: C. Lund, L. Fortnow, H. Karloff, N. Nisan, "Algebraic methods
-- for interactive proof systems", J. ACM 39 (1992); J. Thaler, Proofs,
-- Arguments, and Zero-Knowledge, §4.1,
-- https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf
open import Algebra.Bundles using (CommutativeRing)
module Multilinear.Sumcheck {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Level using (_⊔_)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Multilinear R using (Table; mle; mle-cong; mle-+; mle-scale)
open import Bits.Walsh R using (Σ; Σ-cong; Σ-+; Σ-*ˡ)

-- The line through (0, g₀) and (1, g₁), evaluated at r.
line : Carrier × Carrier → Carrier → Carrier
line (g₀ , g₁) r = (1# - r) * g₀ + r * g₁

-- Restrict the first variable to r.
fold : ∀ {n} → Carrier → Table (suc n) → Table n
fold r w b = (1# - r) * w (false ∷ b) + r * w (true ∷ b)

-- Honest round message: sums over the two halves of the cube.
message : ∀ {n} → Table (suc n) → Carrier × Carrier
message w = Σ (λ b → w (false ∷ b)) , Σ (λ b → w (true ∷ b))

prove : ∀ {n} → Table n → Vec Carrier n → Vec (Carrier × Carrier) n
prove w [] = []
prove w (r ∷ rs) = message w ∷ prove (fold r w) rs

-- The verifier accepts claim c about the oracle f with challenges rs and
-- messages ms.
Accept : ∀ {n} → Carrier → (Vec Carrier n → Carrier) → Vec Carrier n → Vec (Carrier × Carrier) n → Set ℓ
Accept c f [] [] = c ≈ f []
Accept c f (r ∷ rs) ((g₀ , g₁) ∷ ms) = g₀ + g₁ ≈ c × Accept (line (g₀ , g₁) r) (λ xs → f (r ∷ xs)) rs ms

------------------------------------------------------------------------
-- Folding commutes with summation and with the multilinear extension.

Σ-fold : ∀ {n} r (w : Table (suc n)) → Σ (fold r w) ≈ line (message w) r
Σ-fold {n} r w = trans (Σ-+ {n} _ _) (+-cong (Σ-*ˡ {n} _ _) (Σ-*ˡ {n} _ _))

mle-fold : ∀ {n} r (w : Table (suc n)) xs → mle w (r ∷ xs) ≈ mle (fold r w) xs
mle-fold r w xs = sym (trans (mle-+ _ _ xs) (+-cong (mle-scale _ _ xs) (mle-scale _ _ xs)))

------------------------------------------------------------------------
-- Completeness

complete : ∀ {n} (w : Table n) (f : Vec Carrier n → Carrier) → (∀ xs → f xs ≈ mle w xs) →
  ∀ {c} → c ≈ Σ w → ∀ rs → Accept c f rs (prove w rs)
complete w f f≈ c≈ [] = trans c≈ (sym (f≈ []))
complete w f f≈ c≈ (r ∷ rs) =
  sym c≈ ,
  complete (fold r w) (λ xs → f (r ∷ xs)) (λ xs → trans (f≈ (r ∷ xs)) (mle-fold r w xs))
    (sym (Σ-fold r w)) rs

completeness : ∀ {n} (w : Table n) rs → Accept (Σ w) (mle w) rs (prove w rs)
completeness w = complete w (mle w) (λ _ → refl) refl

------------------------------------------------------------------------
-- Soundness

-- A bad round: the sent message differs from the honest one, but both
-- lines agree at the challenge.
data Bad : ∀ {n} → Table n → Vec Carrier n → Vec (Carrier × Carrier) n → Set (c ⊔ ℓ) where
  here : ∀ {n} {w : Table (suc n)} {r rs g₀ g₁ ms} →
    ¬ (g₀ ≈ proj₁ (message w) × g₁ ≈ proj₂ (message w)) →
    line (g₀ , g₁) r ≈ line (message w) r →
    Bad w (r ∷ rs) ((g₀ , g₁) ∷ ms)
  there : ∀ {n} {w : Table (suc n)} {r rs m ms} →
    Bad (fold r w) rs ms → Bad w (r ∷ rs) (m ∷ ms)

module Soundness (_≟_ : Decidable _≈_) where

  sound : ∀ {n} (w : Table n) (f : Vec Carrier n → Carrier) → (∀ xs → f xs ≈ mle w xs) →
    ∀ {c} rs ms → Accept c f rs ms → c ≈ Σ w ⊎ Bad w rs ms
  sound w f f≈ [] [] acc = inj₁ (trans acc (f≈ []))
  sound w f f≈ (r ∷ rs) ((g₀ , g₁) ∷ ms) (sum≈ , acc)
    with sound (fold r w) (λ xs → f (r ∷ xs)) (λ xs → trans (f≈ (r ∷ xs)) (mle-fold r w xs)) rs ms acc
  ... | inj₂ bad = inj₂ (there bad)
  ... | inj₁ next with g₀ ≟ proj₁ (message w) | g₁ ≟ proj₂ (message w)
  ...   | yes e₀ | yes e₁ = inj₁ (trans (sym sum≈) (+-cong e₀ e₁))
  ...   | no ne | _ = inj₂ (here (λ (e , _) → ne e) (trans next (Σ-fold r w)))
  ...   | yes _ | no ne = inj₂ (here (λ (_ , e) → ne e) (trans next (Σ-fold r w)))

  -- An accepted claim is either true or exposes a bad round.
  soundness : ∀ {n} (w : Table n) {c} rs ms → Accept c (mle w) rs ms → c ≈ Σ w ⊎ Bad w rs ms
  soundness w = sound w (mle w) (λ _ → refl)
