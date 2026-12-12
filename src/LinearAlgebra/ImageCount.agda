{-# OPTIONS --safe --without-K #-}
-- Fibres and images of linear maps over a finite field; Sylvester's rank
-- inequality.
--
-- Let F be a field on Fin q and A an m × n matrix, viewed as the map
-- v ↦ A·v from F^n to F^m. Its fibre over b has q^nullity(A) elements if
-- A·x = b is solvable (`fibre-reachable`, by
-- `SolutionCount.solution-count`) and none otherwise
-- (`fibre-unreachable`). Summing fibres counts F^n
-- (`Probability.Finite.Map.fibres-total`), so
--   q^nullity(A) · |im A| = q^n = q^(rank A + nullity A),
-- and cancelling gives |im A| = q^rank(A) (`image-count`).
-- For B (n × p): A(B·x) = (AB)·x, and the change of variables
-- `Map.sum-fibres` along x ↦ B·x gives
--   |ker AB| = Σ_{y ∈ ker A} |B⁻¹(y)| ≤ |ker A| · |ker B|,
-- hence nullity(AB) ≤ nullity A + nullity B (`nullity-product`) and
-- Sylvester's inequality rank A + rank B ≤ n + rank(AB) (`sylvester`).
-- Image inclusion im(AB) ⊆ im A gives rank(AB) ≤ rank A (`rank-productʳ`).
-- Constructive finite-field counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/Rank.lean,
--   `rank_add_rank_le_rank_mul_add_card`.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter IV, §3; J. J. Sylvester (1884), rank inequality.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ImageCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; *-comm; *-monoʳ-≤; +-monoʳ-≤; +-cancelʳ-≤; *-cancelˡ-≡;
         m^n≢0; ^-distribˡ-+-*; ^-monoʳ-≤; ≤?; ≰⇒>; <-irrefl; <-≤-trans; m<m*n; *-identityʳ; *-zeroʳ; *-monoˡ-≤; +-assoc)
  renaming (_≤?_ to _≤ℕ?_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; tabulate; lookup)
open import Data.Vec.Properties using (≡-dec; lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Bool.Base using (if_then_else_; true; false)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
import Relation.Binary.PropositionalEquality as P
import Probability.Finite as PF
open import Data.List.Base using ([]; _∷_)
open import Probability.FixedWeight using (count-total; total)
open import Counting.Finite using (vectors; indicator; does-⇔)
open import Counting.FunctionCount using (countF; countF-all)
open import Counting.FiniteBridge using (finite-setoid; count-agrees)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution; decide)
open import LinearAlgebra.KernelCount isField inverse using (kernel?)
open import LinearAlgebra.ConditionalFibre isField inverse nontrivial using (kernel-count-vectors)
open import LinearAlgebra.SolutionCount isField inverse nontrivial using (solution?; solution-count)

V : ℕ → Set
V n = Vec (Fin q) n

space : ∀ n → PF.Finite (P.setoid (V n))
space n = finite-setoid (vectors q n) (≡-dec _≟_)

Σ[_] : ∀ n → (V n → ℕ) → ℕ
Σ[ n ] g = PF.Finite.sum (space n) g

-- v ↦ A·v on tables.
apply : ∀ {m n} → Matrix m n → V n → V m
apply A v = tabulate (λ i → dot (A i) (lookup v))

------------------------------------------------------------------------
-- Arithmetic helpers

private
  q≥1 : 1 ≤ q
  q≥1 = go 𝟙
    where
    go : ∀ {k} → Fin k → 1 ≤ k
    go {suc _} _ = s≤s z≤n

  q≥2 : 2 ≤ q
  q≥2 = go 𝟙 𝟘 nontrivial
    where
    go : ∀ {k} (a b : Fin k) → a ≢ b → 2 ≤ k
    go {suc zero} Fin.zero Fin.zero ne = ⊥-elim (ne refl)
      where import Data.Fin.Base as Fin
    go {suc (suc _)} _ _ _ = s≤s (s≤s z≤n)

  instance
    nz : ℕ.NonZero q
    nz = ℕ.>-nonZero q≥1

  total-zero : ∀ {A : Set} xs → total {A} (λ _ → 0) xs ≡ 0
  total-zero [] = refl
  total-zero (x ∷ xs) = total-zero xs

  indicator≤1 : ∀ b → indicator b ≤ 1
  indicator≤1 true = s≤s z≤n
  indicator≤1 false = z≤n

-- q^a ≤ q^b ⇒ a ≤ b, since q ≥ 2.
power-cancel : ∀ a b → q ^ a ≤ q ^ b → a ≤ b
power-cancel a b le with a ≤ℕ? b
... | yes a≤b = a≤b
... | no a≰b = ⊥-elim (<-irrefl refl (<-≤-trans step (≤-trans (^-monoʳ-≤ q (≰⇒> a≰b)) le)))
  where
  step : q ^ b ℕ.< q ^ suc b
  step = subst (q ^ b ℕ.<_) (*-comm (q ^ b) q) (m<m*n (q ^ b) q {{m^n≢0 q b}} q≥2)

-- Sums of indicators over the setoid are table counts.
bridge : ∀ {n} {P : Row n → Set} (P? : ∀ x → Dec (P x)) → Σ[ n ] (λ v → indicator (does (P? (lookup v)))) ≡ countF P?
bridge {n} P? = sym (count-agrees (vectors q n) (≡-dec _≟_) (λ v → P? (lookup v)))

size-space : ∀ n → PF.Finite.size (space n) ≡ q ^ n
size-space n = trans (sym (PF.Finite.sum-one (space n)))
  (trans (sym (count-agrees (vectors q n) (≡-dec _≟_) {Q = λ _ → ⊤} (λ _ → yes tt))) (countF-all n q))

------------------------------------------------------------------------
-- Fibres and the image

module Fibres {m n} (A : Matrix m n) where
  open PF.Map (space n) (space m) (apply A) public using (fibre; sum-fibres; fibres-total)

  Reachable : V m → Set
  Reachable b = Σ (Row n) (Solution A (lookup b))

  reach? : ∀ b → Dec (Reachable b)
  reach? b with decide A (lookup b)
  ... | inj₁ s = yes s
  ... | inj₂ none = no (λ (x , s) → none x s)

  hits : ∀ v b → apply A v ≡ b → Solution A (lookup b) (lookup v)
  hits v b e i = trans (sym (lookup∘tabulate _ i)) (cong (λ w → lookup w i) e)

  hits⁻ : ∀ v b → Solution A (lookup b) (lookup v) → apply A v ≡ b
  hits⁻ v b s = trans (tabulate-cong s) (tabulate∘lookup b)

  fibre-solutions : ∀ b → fibre b ≡ countF (solution? A (lookup b))
  fibre-solutions b = trans (count-total (λ v → does (apply A v ≟ᵥ b)) (PF.Finite.elements (space n)))
    (trans (PF.Finite.sum-cong (space n) (λ v → cong indicator (does-⇔ (hits v b) (hits⁻ v b) (apply A v ≟ᵥ b) (solution? A (lookup b) (lookup v)))))
           (bridge (solution? A (lookup b))))
    where
    _≟ᵥ_ = ≡-dec _≟_

  fibre-reachable : ∀ b → Reachable b → fibre b ≡ q ^ Solve.nullity A
  fibre-reachable b (x , s) = trans (fibre-solutions b) (solution-count A (lookup b) x s)

  fibre-unreachable : ∀ b → ¬ Reachable b → fibre b ≡ 0
  fibre-unreachable b none = trans (fibre-solutions b)
    (trans (sym (bridge (solution? A (lookup b))))
      (trans (PF.Finite.sum-cong (space n) zero-at) (total-zero (PF.Finite.elements (space n)))))
    where
    zero-at : ∀ v → indicator (does (solution? A (lookup b) (lookup v))) ≡ 0
    zero-at v with solution? A (lookup b) (lookup v)
    ... | yes s = ⊥-elim (none (lookup v , s))
    ... | no _ = refl

  fibre-indicator : ∀ b → fibre b ≡ q ^ Solve.nullity A * indicator (does (reach? b))
  fibre-indicator b with reach? b
  ... | yes r = trans (fibre-reachable b r) (sym (*-identityʳ _))
  ... | no r = trans (fibre-unreachable b r) (sym (*-zeroʳ (q ^ Solve.nullity A)))

  fibre≤ : ∀ b → fibre b ≤ q ^ Solve.nullity A
  fibre≤ b = subst (_≤ q ^ Solve.nullity A) (sym (fibre-indicator b))
    (subst (q ^ Solve.nullity A * indicator (does (reach? b)) ≤_) (*-identityʳ _) (*-monoʳ-≤ (q ^ Solve.nullity A) (indicator≤1 _)))

  -- |im A|.
  image : ℕ
  image = Σ[ m ] (λ b → indicator (does (reach? b)))

  image-count : image ≡ q ^ Solve.rank A
  image-count = *-cancelˡ-≡ image (q ^ Solve.rank A) (q ^ Solve.nullity A) {{m^n≢0 q (Solve.nullity A)}} (begin
    q ^ Solve.nullity A * image                                  ≡⟨ sym (Probability.ListTotals.total-scale (q ^ Solve.nullity A) (λ b → indicator (does (reach? b))) (PF.Finite.elements (space m))) ⟩
    Σ[ m ] (λ b → q ^ Solve.nullity A * indicator (does (reach? b))) ≡⟨ sym (PF.Finite.sum-cong (space m) fibre-indicator) ⟩
    Σ[ m ] fibre                                                 ≡⟨ fibres-total ⟩
    PF.Finite.size (space n)                                     ≡⟨ size-space n ⟩
    q ^ n                                                        ≡⟨ cong (q ^_) (sym (Solve.rank-nullity A)) ⟩
    q ^ (Solve.rank A + Solve.nullity A)                         ≡⟨ ^-distribˡ-+-* q (Solve.rank A) _ ⟩
    q ^ Solve.rank A * q ^ Solve.nullity A                       ≡⟨ *-comm (q ^ Solve.rank A) _ ⟩
    q ^ Solve.nullity A * q ^ Solve.rank A                       ∎)
    where
    open P.≡-Reasoning
    import Probability.ListTotals

------------------------------------------------------------------------
-- Products

_∙_ : ∀ {m n p} → Matrix m n → Matrix n p → Matrix m p
(A ∙ B) i k = dot (A i) (λ j → B j k)

module Product {m n p} (A : Matrix m n) (B : Matrix n p) where
  private
    module FB = Fibres B
    module FA = Fibres A
    module FAB = Fibres (A ∙ B)

  -- (AB)·x = A·(B·x).
  assoc : ∀ i x → dot ((A ∙ B) i) x ≡ dot (A i) (λ j → dot (B j) x)
  assoc i x = sym (dot-dot (A i) B x)

  kernel-count : ∀ {k l} (H : Matrix k l) → Σ[ l ] (λ v → indicator (does (kernel? H (lookup v)))) ≡ q ^ Solve.nullity H
  kernel-count H = trans (bridge (kernel? H)) (kernel-count-vectors H)

  nullity-product : Solve.nullity (A ∙ B) ≤ Solve.nullity A + Solve.nullity B
  nullity-product = power-cancel _ _ (begin
    q ^ Solve.nullity (A ∙ B)                              ≡⟨ sym (kernel-count (A ∙ B)) ⟩
    Σ[ p ] (λ v → indicator (does (kernel? (A ∙ B) (lookup v)))) ≡⟨ PF.Finite.sum-cong (space p) same ⟩
    Σ[ p ] (λ v → h (apply B v))                           ≡⟨ FB.sum-fibres h (cong h) ⟩
    Σ[ n ] (λ y → FB.fibre y * h y)                        ≤⟨ PF.total-mono (λ y → *-monoˡ-≤ (h y) (FB.fibre≤ y)) (PF.Finite.elements (space n)) ⟩
    Σ[ n ] (λ y → q ^ Solve.nullity B * h y)               ≡⟨ Probability.ListTotals.total-scale (q ^ Solve.nullity B) h (PF.Finite.elements (space n)) ⟩
    q ^ Solve.nullity B * Σ[ n ] h                         ≡⟨ cong (q ^ Solve.nullity B *_) (kernel-count A) ⟩
    q ^ Solve.nullity B * q ^ Solve.nullity A              ≡⟨ *-comm (q ^ Solve.nullity B) (q ^ Solve.nullity A) ⟩
    q ^ Solve.nullity A * q ^ Solve.nullity B              ≡⟨ sym (^-distribˡ-+-* q (Solve.nullity A) (Solve.nullity B)) ⟩
    q ^ (Solve.nullity A + Solve.nullity B)                ∎)
    where
    open Data.Nat.Properties.≤-Reasoning
    import Data.Nat.Properties
    import Probability.ListTotals
    h : V n → ℕ
    h y = indicator (does (kernel? A (lookup y)))
    -- The integrand: v ∈ ker AB iff B·v ∈ ker A.
    same : ∀ v → indicator (does (kernel? (A ∙ B) (lookup v))) ≡ h (apply B v)
    same v = cong indicator (does-⇔
      (λ k i → trans (dot-cong (A i) (λ j → lookup∘tabulate _ j)) (trans (sym (assoc i (lookup v))) (k i)))
      (λ k i → trans (assoc i (lookup v)) (trans (sym (dot-cong (A i) (λ j → lookup∘tabulate _ j))) (k i)))
      (kernel? (A ∙ B) (lookup v)) (kernel? A (lookup (apply B v))))

  -- Sylvester: rank A + rank B ≤ n + rank(AB).
  sylvester : Solve.rank A + Solve.rank B ≤ n + Solve.rank (A ∙ B)
  sylvester = +-cancelʳ-≤ (Solve.nullity (A ∙ B)) _ _ (begin
    (rA + rB) + νAB                ≤⟨ +-monoʳ-≤ (rA + rB) nullity-product ⟩
    (rA + rB) + (νA + νB)          ≡⟨ regroup rA rB νA νB ⟩
    (rA + νA) + (rB + νB)          ≡⟨ P.cong₂ _+_ (Solve.rank-nullity A) (Solve.rank-nullity B) ⟩
    n + p                          ≡⟨ cong (n +_) (sym (Solve.rank-nullity (A ∙ B))) ⟩
    n + (rAB + νAB)                ≡⟨ sym (Data.Nat.Properties.+-assoc n rAB νAB) ⟩
    (n + rAB) + νAB                ∎)
    where
    open Data.Nat.Properties.≤-Reasoning
    import Data.Nat.Properties
    rA = Solve.rank A
    rB = Solve.rank B
    rAB = Solve.rank (A ∙ B)
    νA = Solve.nullity A
    νB = Solve.nullity B
    νAB = Solve.nullity (A ∙ B)
    regroup : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    regroup = solve-∀

  -- im(AB) ⊆ im A, so rank(AB) ≤ rank A.
  rank-productʳ : Solve.rank (A ∙ B) ≤ Solve.rank A
  rank-productʳ = power-cancel _ _ (subst₂′ FAB.image-count FA.image-count
    (PF.total-mono one (PF.Finite.elements (space m))))
    where
    subst₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → a ≤ b → c ≤ d
    subst₂′ refl refl le = le
    one : ∀ b → indicator (does (FAB.reach? b)) ≤ indicator (does (FA.reach? b))
    one b with FAB.reach? b | FA.reach? b
    ... | yes _ | yes _ = s≤s z≤n
    ... | yes (x , s) | no none = ⊥-elim (none ((λ j → dot (B j) x) , λ i → trans (sym (assoc i x)) (s i)))
    ... | no _ | _ = z≤n
