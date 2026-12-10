{-# OPTIONS --safe --without-K #-}
-- Shamir secret sharing over a commutative ring.
--
-- To share s with threshold t, pick coefficients c₁, …, c_t, let
-- f(X) = s + c₁X + ⋯ + c_tX^t and give party i the value f(αᵢ). Results,
-- where "nodes with units" means all needed differences are invertible
-- (as for distinct points in a field):
--   * sharing is linear in (secret, coefficients) (`share-+`, `share-*`),
--     so parties can add shared secrets locally;
--   * t + 1 shares determine s by interpolation (`reconstruct-correct`);
--   * privacy: for t nonzero points α₁, …, α_t (with 0, α₁, …, α_t nodes
--     with units), every secret s and every view z ∈ Rᵗ, exactly one
--     coefficient vector gives these t shares (`mask-shares`, `mask-unique`).
--     So with uniformly random coefficients, the view of any t parties is
--     uniform whatever the secret; the probability statement itself is not
--     formalized here.
-- Interpolation reuses `Polynomial.Newton` (`interpolate`, `at-nodes`,
-- `recover`) from agda-polynomial-algebra.
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Cryptography/ShannonShamirUniversalHash/
--   ShannonPerfectSecrecyShamirLeftoverHash.lean, `shamirShare`,
--   `shamirShare_add`, `shamirShare_smul`, `shamirReconstruct_eq`,
--   `shamirShare_restrict_uniform`, `shamirShare_hasPerfectSecrecy`
--   (constructive counterpart: commutative rings with explicit inverses
--   instead of finite fields; privacy as an explicit bijection on
--   coefficient vectors instead of a PMF statement).
-- Reference: A. Shamir, "How to share a secret", Comm. ACM 22 (1979),
-- 612–613.
open import Algebra.Bundles using (CommutativeRing)
module Secret.Shamir {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ) renaming (suc to 1+)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tail; zipWith)
open import Data.Vec.Properties using (lookup-map)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Newton R using (Units; interpolate; at-nodes; recover; eval; eval-cong; _≈ᵖ_)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:=_; con)
open import Data.Integer.Base using (+_)

-- Party i receives f(αᵢ) with f = s + c₁X + ⋯ + c_tX^t.
share : ∀ {n t} → Vec Carrier n → Carrier → Vec Carrier t → Vec Carrier n
share αs s cs = map (eval (s ∷ cs)) αs

share-at : ∀ {n t} (αs : Vec Carrier n) s (cs : Vec Carrier t) i →
  lookup (share αs s cs) i ≈ eval (s ∷ cs) (lookup αs i)
share-at αs s cs i = reflexive (lookup-map i (eval (s ∷ cs)) αs)

------------------------------------------------------------------------
-- Linearity

private
  eval-+ : ∀ {t} (p q : Vec Carrier t) x → eval (zipWith _+_ p q) x ≈ eval p x + eval q x
  eval-+ [] [] x = sym (+-identityʳ 0#)
  eval-+ (a ∷ p) (b ∷ q) x = trans (+-congˡ (*-congˡ (eval-+ p q x)))
    (solve 5 (λ a b x u v → (a :+ b) :+ x :* (u :+ v) := (a :+ x :* u) :+ (b :+ x :* v)) refl a b x (eval p x) (eval q x))

  eval-* : ∀ {t} k (p : Vec Carrier t) x → eval (map (k *_) p) x ≈ k * eval p x
  eval-* k [] x = sym (zeroʳ k)
  eval-* k (a ∷ p) x = trans (+-congˡ (*-congˡ (eval-* k p x)))
    (solve 4 (λ k a x u → k :* a :+ x :* (k :* u) := k :* (a :+ x :* u)) refl k a x (eval p x))

share-+ : ∀ {n t} (αs : Vec Carrier n) s s′ (cs cs′ : Vec Carrier t) i →
  lookup (share αs (s + s′) (zipWith _+_ cs cs′)) i ≈ lookup (share αs s cs) i + lookup (share αs s′ cs′) i
share-+ αs s s′ cs cs′ i = begin
  lookup (share αs (s + s′) (zipWith _+_ cs cs′)) i         ≈⟨ share-at αs (s + s′) (zipWith _+_ cs cs′) i ⟩
  eval (zipWith _+_ (s ∷ cs) (s′ ∷ cs′)) (lookup αs i)       ≈⟨ eval-+ (s ∷ cs) (s′ ∷ cs′) (lookup αs i) ⟩
  eval (s ∷ cs) (lookup αs i) + eval (s′ ∷ cs′) (lookup αs i) ≈⟨ +-cong (share-at αs s cs i) (share-at αs s′ cs′ i) ⟨
  lookup (share αs s cs) i + lookup (share αs s′ cs′) i       ∎

share-* : ∀ {n t} (αs : Vec Carrier n) k s (cs : Vec Carrier t) i →
  lookup (share αs (k * s) (map (k *_) cs)) i ≈ k * lookup (share αs s cs) i
share-* αs k s cs i = begin
  lookup (share αs (k * s) (map (k *_) cs)) i   ≈⟨ share-at αs (k * s) (map (k *_) cs) i ⟩
  eval (map (k *_) (s ∷ cs)) (lookup αs i)      ≈⟨ eval-* k (s ∷ cs) (lookup αs i) ⟩
  k * eval (s ∷ cs) (lookup αs i)               ≈⟨ *-congˡ (share-at αs s cs i) ⟨
  k * lookup (share αs s cs) i                  ∎

------------------------------------------------------------------------
-- Reconstruction from t + 1 shares

reconstruct : ∀ {t} (αs : Vec Carrier (1+ t)) → Units αs → Vec Carrier (1+ t) → Carrier
reconstruct αs units ys = lookup (interpolate αs units (lookup ys)) zero

reconstruct-correct : ∀ {t} (αs : Vec Carrier (1+ t)) (units : Units αs) s (cs : Vec Carrier t) →
  reconstruct αs units (share αs s cs) ≈ s
reconstruct-correct αs units s cs = recover αs units (lookup (share αs s cs)) (s ∷ cs) (share-at αs s cs) zero

------------------------------------------------------------------------
-- Privacy: t shares are a bijective image of the coefficients

private
  eval-0 : ∀ {t} (p : Vec Carrier (1+ t)) → eval p 0# ≈ lookup p zero
  eval-0 (a ∷ p) = trans (+-congˡ (zeroˡ _)) (+-identityʳ a)

  -- Replace the constant coefficient by s when p(0) ≈ s.
  adjust : ∀ {t} (αs : Vec Carrier t) s z (p : Vec Carrier (1+ t)) →
    (∀ i → eval p (lookup (0# ∷ αs) i) ≈ lookup (s ∷ z) i) →
    ∀ i → eval (s ∷ tail p) (lookup αs i) ≈ lookup z i
  adjust αs s z (a ∷ p) h i = trans (+-congʳ (trans (sym (h zero)) (eval-0 (a ∷ p)))) (h (suc i))

-- The coefficients that make the t shares equal z.
mask : ∀ {t} (αs : Vec Carrier t) → Units (0# ∷ αs) → Carrier → Vec Carrier t → Vec Carrier t
mask αs units s z = tail (interpolate (0# ∷ αs) units (lookup (s ∷ z)))

mask-shares : ∀ {t} (αs : Vec Carrier t) (units : Units (0# ∷ αs)) s z i →
  lookup (share αs s (mask αs units s z)) i ≈ lookup z i
mask-shares αs units s z i = trans (share-at αs s (mask αs units s z) i)
  (adjust αs s z (interpolate (0# ∷ αs) units (lookup (s ∷ z))) (at-nodes (0# ∷ αs) units (lookup (s ∷ z))) i)

mask-unique : ∀ {t} (αs : Vec Carrier t) (units : Units (0# ∷ αs)) s z (cs : Vec Carrier t) →
  (∀ i → lookup (share αs s cs) i ≈ lookup z i) → cs ≈ᵖ mask αs units s z
mask-unique αs units s z cs h i = sym (trans (reflexive (lookup-tail (interpolate (0# ∷ αs) units (lookup (s ∷ z))) i))
                                              (recover (0# ∷ αs) units (lookup (s ∷ z)) (s ∷ cs) table (suc i)))
  where
  lookup-tail : ∀ {t} (p : Vec Carrier (1+ t)) i → lookup (tail p) i P.≡ lookup p (suc i)
  lookup-tail (a ∷ p) i = P.refl
  table : ∀ j → lookup (s ∷ z) j ≈ eval (s ∷ cs) (lookup (0# ∷ αs) j)
  table zero = sym (eval-0 (s ∷ cs))
  table (suc j) = trans (sym (h j)) (share-at αs s cs j)
