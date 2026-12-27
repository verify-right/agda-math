{-# OPTIONS --safe --without-K #-}
-- The trace of a commutator vanishes.
--   tr (A − B) = tr A − tr B                (`trace-sub`)
--   tr (XY − YX) = 0                        (`trace-commutator`)
-- The second follows from the first and from tr (XY) = tr (YX), `Matrix.Trace.tr-cyclic`.
-- Provenance: google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/LinearAlgebra/Matrix/CommutatorTrace.lean, `trace_commutator`.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.TraceCommutator {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CSum
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Ring ring using (sum-neg)
open import Matrix.Trace commutativeSemiring using (tr; tr-cyclic)

-- Entrywise difference of square matrices.
_⊖_ : ∀ {n} → Matrix n n → Matrix n n → Matrix n n
(A ⊖ B) i j = A i j - B i j

trace-sub : ∀ {n} (A B : Matrix n n) → tr (A ⊖ B) ≈ tr A - tr B
trace-sub A B = trans (CSum.∑-distrib-+ (λ i → A i i) (λ i → - B i i)) (+-cong refl (sum-neg (λ i → B i i)))

trace-commutator : ∀ {n} (X Y : Matrix n n) → tr ((X · Y) ⊖ (Y · X)) ≈ 0#
trace-commutator X Y = trans (trace-sub (X · Y) (Y · X)) (trans (+-cong (tr-cyclic X Y) refl) (-‿inverseʳ _))
