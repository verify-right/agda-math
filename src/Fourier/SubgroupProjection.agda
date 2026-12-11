{-# OPTIONS --safe --without-K #-}
-- The normalized subgroup average is an orthogonal projection.
--
-- G is a finite abelian group (enumerated as Fin n). A subgroup H is listed
-- as h : Fin m → G, closed under the operation (each j ↦ hᵢ ∙ hⱼ permutes
-- H, `closed`) and under inverses (ι permutes indices, h(ι j) = −hⱼ).
-- With w·m = 1 put (Ā f)(x) = w·Σⱼ f(x ∙ hⱼ), the average of f over the
-- coset x + H. Then
--   Ā(Ā f) = Ā f                                 (`idempotent`),
--   Σ_x f(x)·(Ā g)(x) = Σ_x (Ā f)(x)·g(x)          (`self-adjoint`),
--   Σ_x (f − Ā f)² = Σ_x f² − Σ_x (Ā f)²           (`pythagoras`),
--   Σ_x (Ā f)² = w·Σ_x f(x)·Σⱼ f(x ∙ hⱼ)            (`coset-collision`),
--   Ā f = f convolved with the uniform law on H     (`averaging-convolution`).
-- For a probability vector p this is C(p) − C(Ā p) = Σ (p − Ā p)², the
-- exact collision drop from averaging over cosets of H.
-- Builds on `Fourier.SubgroupAverage.idempotent` (unnormalized).
-- Source of the demand: PFR/HundredPercent.lean (coset-uniform laws);
-- the projection identity is the standard finite L² computation.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Fourier.Enumeration using (Group)
module Fourier.SubgroupProjection (R : CommutativeRing 0ℓ 0ℓ) {n} (G : Group n)
  {m} (h : Fin m → Fin n)
  (π : Fin m → Permutation m m) (closed : ∀ i j → h (π i ⟨$⟩ʳ j) ≡ Group._∙_ G (h i) (h j))
  (ι : Permutation m m) (inverse : ∀ j → h (ι ⟨$⟩ʳ j) ≡ Group.neg G (h j)) where

open CommutativeRing R
open Group G using (_∙_; neg; assoc; comm; inverseʳ; identityʳ)
open import Data.Integer.Base using (+_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-comm; sum-permute; ∑-distrib-+)
open import Algebra.Definitions.RawMonoid +-rawMonoid using (_×_)
open import Algebra.Properties.Semiring.Mult semiring using (×-assoc-*; ×-congʳ)
open import Matrix.Ring ring using (sum-neg)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_)
open import Fourier.Reindex R using (translate-sum)
open import Algebra.FiniteSums R using (delta; select)
open import Fourier.GroupConvolution R using (module On)
import Fourier.SubgroupAverage R as SA
open import Relation.Binary.Reasoning.Setoid setoid

Av : (Fin n → Carrier) → Fin n → Carrier
Av = SA.Av _∙_ assoc h π closed

module _ (w : Carrier) (unit : w * (m × 1#) ≈ 1#) where

  Ā : (Fin n → Carrier) → Fin n → Carrier
  Ā f x = w * Av f x

  private
    cancel : ∀ a → w * (m × a) ≈ a
    cancel a = begin
      w * (m × a)          ≈⟨ *-congˡ (sym (trans (×-assoc-* m 1# a) (×-congʳ m (*-identityˡ a)))) ⟩
      w * ((m × 1#) * a)   ≈⟨ trans (sym (*-assoc w _ a)) (*-congʳ unit) ⟩
      1# * a               ≈⟨ *-identityˡ a ⟩
      a ∎

  idempotent : ∀ f x → Ā (Ā f) x ≈ Ā f x
  idempotent f x = *-congˡ (begin
    sum (λ j → w * Av f (x ∙ h j))   ≈⟨ sym (*-distribˡ-sum {m} w (λ j → Av f (x ∙ h j))) ⟩
    w * Av (Av f) x                  ≈⟨ *-congˡ (SA.idempotent _∙_ assoc h π closed f x) ⟩
    w * (m × Av f x)                 ≈⟨ cancel (Av f x) ⟩
    Av f x ∎)

  private
    -- (hⱼ ∙ x) ∙ (−hⱼ) = x
    conj : ∀ a x → (a ∙ x) ∙ neg a ≡ x
    conj a x = P.trans (P.cong (_∙ neg a) (comm a x)) (P.trans (assoc x a (neg a)) (P.trans (P.cong (x ∙_) (inverseʳ a)) (identityʳ x)))

    unnormalized-adjoint : ∀ f g → sum (λ x → f x * Av g x) ≈ sum (λ x → Av f x * g x)
    unnormalized-adjoint f g = begin
      sum (λ x → f x * sum (λ j → g (x ∙ h j)))
        ≈⟨ sum-cong-≋ {n} (λ x → *-distribˡ-sum {m} (f x) _) ⟩
      sum (λ x → sum (λ j → f x * g (x ∙ h j)))
        ≈⟨ ∑-comm {n} {m} _ ⟩
      sum (λ j → sum (λ x → f x * g (x ∙ h j)))
        ≈⟨ sum-cong-≋ {m} (λ j → trans (sum-cong-≋ {n} (λ x → reflexive (P.cong₂ (λ a b → f a * g b) (P.sym (conj (h j) x)) (comm x (h j)))))
             (translate-sum G (h j) (λ y → f (y ∙ neg (h j)) * g y))) ⟩
      sum (λ j → sum (λ y → f (y ∙ neg (h j)) * g y))
        ≈⟨ ∑-comm {m} {n} _ ⟩
      sum (λ y → sum (λ j → f (y ∙ neg (h j)) * g y))
        ≈⟨ sum-cong-≋ {n} (λ y → trans (sum-cong-≋ {m} (λ j → reflexive (P.cong (λ a → f (y ∙ a) * g y) (P.sym (inverse j)))))
             (sym (sum-permute (λ j → f (y ∙ h j) * g y) ι))) ⟩
      sum (λ y → sum (λ j → f (y ∙ h j) * g y))
        ≈⟨ sum-cong-≋ {n} (λ y → sym (*-distribʳ-sum {m} (g y) _)) ⟩
      sum (λ y → Av f y * g y) ∎

  self-adjoint : ∀ f g → sum (λ x → f x * Ā g x) ≈ sum (λ x → Ā f x * g x)
  self-adjoint f g = begin
    sum (λ x → f x * (w * Av g x))   ≈⟨ sum-cong-≋ {n} (λ x → solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) refl (f x) w (Av g x)) ⟩
    sum (λ x → w * (f x * Av g x))   ≈⟨ sym (*-distribˡ-sum {n} w _) ⟩
    w * sum (λ x → f x * Av g x)     ≈⟨ *-congˡ (unnormalized-adjoint f g) ⟩
    w * sum (λ x → Av f x * g x)     ≈⟨ *-distribˡ-sum {n} w _ ⟩
    sum (λ x → w * (Av f x * g x))   ≈⟨ sum-cong-≋ {n} (λ x → sym (*-assoc w (Av f x) (g x))) ⟩
    sum (λ x → Ā f x * g x) ∎

  pythagoras : ∀ f → sum (λ x → (f x - Ā f x) * (f x - Ā f x)) ≈ sum (λ x → f x * f x) - sum (λ x → Ā f x * Ā f x)
  pythagoras f = begin
    sum (λ x → (f x - a x) * (f x - a x))
      ≈⟨ sum-cong-≋ {n} (λ x → solve 2 (λ f a → (f :- a) :* (f :- a) := (f :* f :+ (:- (f :* a :+ f :* a))) :+ a :* a) refl (f x) (a x)) ⟩
    sum (λ x → (f x * f x + - (f x * a x + f x * a x)) + a x * a x)
      ≈⟨ trans (∑-distrib-+ {n} _ _) (+-congʳ (trans (∑-distrib-+ {n} _ _) (+-congˡ (trans (sum-neg (λ x → f x * a x + f x * a x)) (-‿cong (∑-distrib-+ {n} _ _)))))) ⟩
    (sum (λ x → f x * f x) + - (sum (λ x → f x * a x) + sum (λ x → f x * a x))) + sum (λ x → a x * a x)
      ≈⟨ +-congʳ (+-congˡ (-‿cong (+-cong cross cross))) ⟩
    (sum (λ x → f x * f x) + - (sum (λ x → a x * a x) + sum (λ x → a x * a x))) + sum (λ x → a x * a x)
      ≈⟨ solve 2 (λ F A → (F :+ (:- (A :+ A))) :+ A := F :- A) refl _ _ ⟩
    sum (λ x → f x * f x) - sum (λ x → a x * a x) ∎
    where
    a = Ā f
    -- Σ f·Āf = Σ f·Ā(Āf) = Σ Āf·Āf
    cross : sum (λ x → f x * a x) ≈ sum (λ x → a x * a x)
    cross = trans (sum-cong-≋ {n} (λ x → *-congˡ (sym (idempotent f x)))) (self-adjoint f a)

  -- Collision of the averaged vector: Σ (Ā f)² = w·Σ_x f(x)·Σⱼ f(x ∙ hⱼ),
  -- i.e. Σ_c P_c²/|H| with P_c the mass of the coset c (each pair x, y in
  -- one coset is counted once per hⱼ with y = x ∙ hⱼ).
  coset-collision : ∀ f → sum (λ x → Ā f x * Ā f x) ≈ w * sum (λ x → f x * Av f x)
  coset-collision f = begin
    sum (λ x → Ā f x * Ā f x)        ≈⟨ sym (self-adjoint f (Ā f)) ⟩
    sum (λ x → f x * Ā (Ā f) x)      ≈⟨ sum-cong-≋ {n} (λ x → *-congˡ (idempotent f x)) ⟩
    sum (λ x → f x * (w * Av f x))   ≈⟨ sum-cong-≋ {n} (λ x → solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) refl (f x) w (Av f x)) ⟩
    sum (λ x → w * (f x * Av f x))   ≈⟨ sym (*-distribˡ-sum {n} w _) ⟩
    w * sum (λ x → f x * Av f x) ∎

  -- The uniform law on H, and averaging as convolution with it.
  uniform : Fin n → Carrier
  uniform x = w * sum (λ j → delta (h j) x)

  averaging-convolution : ∀ f z → On.difference G uniform f z ≈ Ā f z
  averaging-convolution f z = begin
    sum (λ x → (w * sum (λ j → delta (h j) x)) * f (neg x ∙ z))
      ≈⟨ sum-cong-≋ {n} (λ x → trans (*-assoc w _ _) (*-congˡ (*-distribʳ-sum {m} (f (neg x ∙ z)) _))) ⟩
    sum (λ x → w * sum (λ j → delta (h j) x * f (neg x ∙ z)))
      ≈⟨ sym (*-distribˡ-sum {n} w _) ⟩
    w * sum (λ x → sum (λ j → delta (h j) x * f (neg x ∙ z)))
      ≈⟨ *-congˡ (∑-comm {n} {m} _) ⟩
    w * sum (λ j → sum (λ x → delta (h j) x * f (neg x ∙ z)))
      ≈⟨ *-congˡ (sum-cong-≋ {m} (λ j → select n (h j) (λ x → f (neg x ∙ z)))) ⟩
    w * sum (λ j → f (neg (h j) ∙ z))
      ≈⟨ *-congˡ (sum-cong-≋ {m} (λ j → reflexive (P.cong f (P.trans (comm (neg (h j)) z) (P.cong (z ∙_) (P.sym (inverse j))))))) ⟩
    w * sum (λ j → f (z ∙ h (ι ⟨$⟩ʳ j)))
      ≈⟨ *-congˡ (sym (sum-permute (λ j → f (z ∙ h j)) ι)) ⟩
    Ā f z ∎
